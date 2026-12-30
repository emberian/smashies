// SPDX-License-Identifier: AGPL-3.0-only
#![forbid(unsafe_code)]
use serde_json::Value;
use smashies_keeper::{
    crank::{resume_crank, resume_matcher, Crank, Route},
    hex,
    http::Router,
    pir,
    pir_server::{Epoch, Tachyon},
    sha,
    stealth::decapsulate,
    transport::{packet_batch, ChainTransport, JsonRpc},
    unhex, Digest, Relay, Result,
};
use std::{
    env,
    fs::{self, OpenOptions},
    io::{self, Write},
    net::TcpListener,
    path::Path,
    process::{Command, Stdio},
    sync::atomic::{AtomicU64, Ordering},
};
use zeroize::Zeroizing;

const HELP: &str = "smashies-keeper
  crank-plan RELAY ROUTE --rent LAMPORTS [--hashes FILE]
  crank-plan RELAY ROUTE --rpc URL
  crank-plan RELAY ROUTE --abort --rpc URL
  matcher-plan RELAY ROUTE PROGRAM.smsh --rpc URL
  build-epoch LEAVES EPOCH ROOT
  tachyon-prove-gap SPENT NF_HEX
  stealth-unseal KEY CIPHERTEXT SECRET DIVERSIFIER
  serve --bind ADDRESS [--epoch ID ROOT EPOCH]... [--spent SPENT] [--inbox DIR]
    [--notes ID FIRST PROGRAM VAULT ACCOUNT LEAVES RPC]...
    [--page ID FIRST PROGRAM VAULT ACCOUNT RECORDS RPC]...
    [--gaps WINDOW SHARD PROGRAM VAULT ACCOUNT SPENT RPC]...

Keys, roots, leaf lists and spent lists are binary. Plans are unsigned v1 JSON.
Use fresh output files. The server defaults to the local keeper-inbox directory.";

fn save(path: impl AsRef<Path>, data: &[u8]) -> Result<()> {
    let mut opts = OpenOptions::new();
    opts.create_new(true).write(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.mode(0o600);
    }
    let mut f = opts.open(path)?;
    f.write_all(data)?;
    f.sync_all()?;
    Ok(())
}
fn read_keys(path: &str) -> Result<Vec<Digest>> {
    let raw = fs::read(path)?;
    let (keys, tail) = raw.as_chunks();
    if !tail.is_empty() {
        return Err("expected complete 32-byte keys".into());
    }
    Ok(keys.to_vec())
}
fn digest(raw: Vec<u8>) -> Result<Digest> {
    raw.try_into().map_err(|_| "expected 32 bytes".into())
}
fn post(url: &str, request: Value) -> Result<Value> {
    let mut proc = Command::new("curl")
        .args([
            "-q",
            "--silent",
            "--fail",
            "--max-time",
            "30",
            "--proto",
            "=http,https",
            "--max-filesize",
            "16777216",
            "--header",
            "Content-Type: application/json",
            "--data-binary",
            "@-",
            "--url",
            url,
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    serde_json::to_writer(proc.stdin.take().ok_or("RPC input unavailable")?, &request)?;
    let reply = proc.wait_with_output()?;
    if !reply.status.success() {
        return Err("RPC request failed".into());
    }
    Ok(serde_json::from_slice(&reply.stdout)?)
}
fn plan(relay: &str, route: &str, matcher: Option<&str>, options: &[String]) -> Result<()> {
    let relay = Relay::parse(&fs::read(relay)?)?;
    let route: Route = serde_json::from_slice(&fs::read(route)?)?;
    let job = Crank::new(&route, &relay)?;
    let output = match options {
        [abort, flag, url] if abort == "--abort" && flag == "--rpc" && matcher.is_none() => {
            let mut rpc = JsonRpc::new(|q| post(url, q));
            let snapshot = rpc.accounts(&[route.scratch.0, route.receipt()])?;
            let close = job.close_scratch(&snapshot)?;
            rpc.execute(route.payer.0, &[close])?;
            rpc.batch.ok_or("missing abort packet")?
        }
        [flag, url] if flag == "--rpc" => {
            let mut rpc = JsonRpc::new(|q| post(url, q));
            let result = if let Some(file) = matcher {
                let key = smashies_keeper::crank::page_address(route.program.0, route.payer.0, 2);
                if relay.action() != 15 || key != route.smsh.0 {
                    return Err("expected uploader smsh PDA and PropVault action".into());
                }
                resume_matcher(
                    &mut rpc,
                    route.program.0,
                    route.payer.0,
                    &fs::read(file)?,
                    relay.policy(),
                )?
            } else {
                resume_crank(&mut rpc, &job)?
            };
            rpc.batch
                .unwrap_or_else(|| serde_json::json!({"status":format!("{result:?}"),"packets":[]}))
        }
        [flag, rent, tail @ ..] if flag == "--rent" && matcher.is_none() => {
            let hashes = match tail {
                [] => Vec::new(),
                [flag, file] if flag == "--hashes" => fs::read_to_string(file)?
                    .lines()
                    .map(str::parse)
                    .collect::<std::result::Result<Vec<_>, _>>()?,
                _ => return Err(HELP.into()),
            };
            packet_batch(route.payer.0, &job.initial_plan(rent.parse()?)?, &hashes)?
        }
        _ => return Err(HELP.into()),
    };
    serde_json::to_writer(io::stdout().lock(), &output)?;
    println!();
    Ok(())
}

fn persist(dir: &Path, relay: &Relay) -> Result<()> {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let id = hex(&sha(&[relay.statement(), relay.proof()]));
    let path = dir.join(format!("{id}.smashrelay"));
    let tmp = dir.join(format!(
        ".{}.{}.tmp",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    let encoded = relay.encode()?;
    save(&tmp, &encoded)?;
    let linked = fs::hard_link(&tmp, &path);
    fs::remove_file(tmp)?;
    match linked {
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists && fs::read(path)? == encoded => Ok(()),
        other => Ok(other?),
    }
}

fn serve(bind: &str, mut options: &[String]) -> Result<()> {
    let mut router = Router::default();
    let mut inbox = Path::new("keeper-inbox");
    while !options.is_empty() {
        options = match options {
            [flag, id, page, program, vault, account, file, url, tail @ ..]
                if matches!(flag.as_str(), "--notes" | "--page" | "--gaps") =>
            {
                let id = id.parse()?;
                let program = program.parse()?;
                let account = account.parse()?;
                let vault = vault.parse()?;
                let data = pir::finalized_account(program, account, |q| post(url, q))?;
                let (first, db) = if flag == "--page" {
                    let first = page.parse()?;
                    (
                        first,
                        pir::archived(fs::read(file)?, first, id, vault, account, &data)?,
                    )
                } else if flag == "--notes" {
                    let first = page.parse()?;
                    (
                        first,
                        pir::notes(&read_keys(file)?, first, id, vault, account, &data)?,
                    )
                } else {
                    let shard = page.parse()?;
                    if account != smashies_keeper::settlement::shard_address(program, vault, shard)
                    {
                        return Err("wrong shard account".into());
                    }
                    (
                        pir::gap_selector(shard),
                        pir::gaps(&read_keys(file)?, id, shard, vault, &data)?,
                    )
                };
                if (first == 0 && router.epochs.contains_key(&id))
                    || router.pages.insert((id, first), db).is_some()
                {
                    return Err("duplicate page".into());
                }
                tail
            }
            [flag, id, root, path, tail @ ..] if flag == "--epoch" => {
                let epoch = Epoch::load(digest(fs::read(root)?)?, fs::read(path)?)?;
                if router.pages.contains_key(&(id.parse()?, 0))
                    || router.epochs.insert(id.parse()?, epoch).is_some()
                {
                    return Err("duplicate epoch".into());
                }
                tail
            }
            [flag, file, tail @ ..] if flag == "--spent" => {
                router.index = Some(Tachyon::build(&read_keys(file)?));
                tail
            }
            [flag, path, tail @ ..] if flag == "--inbox" => {
                inbox = Path::new(path);
                tail
            }
            _ => return Err(HELP.into()),
        };
    }
    let listener = TcpListener::bind(bind)?;
    fs::create_dir_all(inbox)?;
    println!("Listening on {}", listener.local_addr()?);
    router.serve(listener, |r| persist(inbox, r))
}
fn run() -> Result<()> {
    let args = env::args().skip(1).collect::<Vec<_>>();
    match args.as_slice() {
        [] => println!("{HELP}"),
        [cmd] if cmd == "--help" || cmd == "help" => println!("{HELP}"),
        [cmd, r, route, opts @ ..] if cmd == "crank-plan" => plan(r, route, None, opts)?,
        [cmd, r, route, smsh, opts @ ..] if cmd == "matcher-plan" => {
            plan(r, route, Some(smsh), opts)?
        }
        [cmd, leaves, file, root] if cmd == "build-epoch" => {
            let epoch = Epoch::build(&read_keys(leaves)?)?;
            save(file, epoch.bytes())?;
            save(root, &epoch.root())?;
            println!("{}", hex(&epoch.root()));
        }
        [cmd, spent, nf] if cmd == "tachyon-prove-gap" => {
            let tree = Tachyon::build(&read_keys(spent)?);
            let proof = tree
                .prove_gap(&digest(unhex(nf)?)?)
                .ok_or("nullifier already spent")?;
            println!("{}", proof.json(&tree.root()));
        }
        [cmd, key, cipher, secret, div] if cmd == "stealth-unseal" => {
            let key = Zeroizing::new(fs::read(key)?);
            let (m, d) = decapsulate(
                key.as_slice()
                    .try_into()
                    .map_err(|_| "expected 32-byte viewing key")?,
                &fs::read(cipher)?,
            )?;
            let message = Zeroizing::new(m);
            save(secret, message.as_ref())?;
            save(div, &d)?;
        }
        [cmd, flag, bind, opts @ ..] if cmd == "serve" && flag == "--bind" => serve(bind, opts)?,
        _ => return Err(HELP.into()),
    }
    Ok(())
}
fn main() {
    if let Err(e) = run() {
        eprintln!("{e}");
        std::process::exit(1)
    }
}

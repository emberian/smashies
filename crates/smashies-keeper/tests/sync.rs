// SPDX-License-Identifier: AGPL-3.0-only
mod support;
use smashies_keeper::{abi::P_LS, hex, pir_server::*, sha, stealth::*};
use std::fs;
use support::Run;

impl Run {
    fn write(&self, file: &str, data: &[u8]) {
        fs::write(self.0.join(file), data).unwrap()
    }
}

fn check_pir(run: &Run, db: &Epoch) {
    // Lean's 1,568 independent full polynomial products take longer than
    // the entire guest test. Reuse only an identical successful invocation.
    let fingerprint = sha(&[b"pir-sync 173", &run.cli_hash(), &db.root(), db.bytes()]);
    let cache = support::root()
        .join("target")
        .join(format!("keeper-pir-{}", hex(&fingerprint)));
    let expected = format!("verified commitment {}", hex(&sha(&[&[173]])));
    if std::env::var_os("SMASHIES_REFRESH_PIR").is_none()
        && fs::read_to_string(&cache).is_ok_and(|s| s == expected)
    {
        println!("pir-sync 173 matched cached Lean output for this executable, root and database");
        return;
    }
    let output = run.cli(&["pir-sync", "173", "root", "bundle.epoch"]);
    assert_eq!(output.trim(), expected);
    println!("pir-sync 173 {}", output.trim());
    fs::write(cache, output.trim()).unwrap();
}

#[test]
fn stealth_matches_lean() {
    let run = Run::new();
    let key = sha(&[b"view"]);
    let msg = sha(&[b"note"]);
    let d = std::array::from_fn(|i| 255 - i as u8);
    run.write("key", &key);
    run.write("msg", &msg);
    run.write("d", &d);
    run.cli(&["stealth-address", "key", "d", "addr"]);
    let a = address(&key, &d);
    assert_eq!(a, run.read("addr"));
    run.cli(&["stealth-seal", "addr", "msg", "ct"]);
    let mut c = encapsulate(&a, &msg).unwrap();
    assert_eq!(c, run.read("ct"));
    run.cli(&["stealth-open", "key", "ct", "plain", "div"]);
    let (opened, div) = decapsulate(&key, &c).unwrap();
    assert_eq!(opened.as_slice(), run.read("plain"));
    assert_eq!(div.as_slice(), run.read("div"));
    assert_eq!((opened, div), (msg, d));
    c[3087] ^= 1;
    assert!(decapsulate(&key, &c).is_err());
    c[..4].copy_from_slice(&(P_LS as u32).to_le_bytes());
    assert!(decapsulate(&key, &c).is_err());
}

fn epoch() -> Epoch {
    Epoch::build(&(0..=255).map(|i| sha(&[&[i]])).collect::<Vec<_>>()).unwrap()
}
#[test]
fn epoch_authenticated_by_lean_and_browser() {
    let run = Run::new();
    let db = epoch();
    assert_eq!(db.bytes().len(), 256 * 1568);
    run.write("bundle.epoch", db.bytes());
    run.write("root", &db.root());
    check_pir(&run, &db);
    let js = r#"
      import {readFileSync} from 'node:fs';
      import {verifyShard,recordBytes} from './web/src/private-sync.js';
      import {merkleTree} from './web/src/spliff-wire.js';
      import {concat} from './web/src/bytes.js';
      const data=readFileSync(process.argv[1]), root=readFileSync(process.argv[2]);
      const records=Array.from({length:256},(_,i)=>data.subarray(i*recordBytes,(i+1)*recordBytes));
      const leaves=records.map((r,i)=>verifyShard(r,i,root));
      const tree=merkleTree(leaves);
      if (!root.equals(tree.anchor) || !data.equals(concat(...leaves.map((l,i)=>concat(l,...tree.path(i)))))) process.exit(1);
    "#;
    assert!(std::process::Command::new("node")
        .current_dir(support::root())
        .args(["--input-type=module", "-e", js])
        .arg(run.0.join("bundle.epoch"))
        .arg(run.0.join("root"))
        .status()
        .unwrap()
        .success());
    let mut bad = db.bytes().to_vec();
    bad[12345] ^= 1;
    assert!(Epoch::load(db.root(), bad).is_err());
}

#[test]
fn masked_response_recovers_all_bytes() {
    // z=X, k=17. Build setup b=X*a+conjugate(mask), then cancel
    // the returned encrypted hint with coefficient 16 of each u.
    let db = epoch();
    let a = |i: usize| (i as i64 * 7981 + 7) % P_LS;
    let mask = |i: usize| (i as i64 * 195239 + 193) % P_LS;
    let mut q = vec![17];
    for field in 0..3 {
        for i in 0..256 {
            let v = match field {
                0 => a(i),
                1 => {
                    if i == 0 {
                        -a(255) + mask(0)
                    } else {
                        a(i - 1) - mask(256 - i)
                    }
                }
                _ => {
                    (if i < 17 { -mask(239 + i) } else { mask(i - 17) })
                        + if i == 173 { DELTA } else { 0 }
                }
            };
            q.extend((v.rem_euclid(P_LS) as u32).to_le_bytes());
        }
    }
    let reply = db.respond(&q).unwrap();
    assert_eq!(reply.len(), REPLY_BYTES);
    let mut record = Vec::new();
    for r in reply.chunks_exact(1028) {
        let coeff =
            |i: usize| i64::from(u32::from_le_bytes(r[i * 4..i * 4 + 4].try_into().unwrap()));
        let value = (coeff(256) + coeff(16) + DELTA / 2) % P_LS / DELTA;
        record.push(u8::try_from(value).unwrap());
    }
    assert_eq!(
        verify_shard(&db.root(), 173, &record).unwrap(),
        sha(&[&[173]])
    );
    let row = std::array::from_fn(|i| i as u8);
    let h = rotated_hints(&row, &q[1..1025]).unwrap();
    let expected = (0..256)
        .map(|i| i as i64 * if i < 17 { -a(239 + i) } else { a(i - 17) })
        .sum::<i64>()
        .rem_euclid(P_LS);
    assert_eq!(h[17], expected);
    q[1..5].fill(255);
    assert!(db.respond(&q).is_err());
}

#[test]
fn tachyon_lean_materialize_and_opening() {
    // Lean materialize [27,4,11,9,top-1,8], opening 3 at n=10.
    let nf = |i| {
        let mut x = [0; 32];
        x[31] = i;
        x
    };
    let t = Tachyon::build(&[nf(26), nf(3), nf(10), nf(8), [255; 32], nf(7), nf(7)]);
    assert_eq!(
        hex(&t.root()),
        "f21cd86b6be4cba2d032e1078d01bb92b4cac0c2ec04f84de6e400359f86000d"
    );
    let mut g = t.prove_gap(&nf(9)).unwrap();
    assert_eq!((g.index, g.lo[0], g.hi[0]), (3, 9, 11));
    assert_eq!(
        hex(g.siblings.as_flattened()),
        concat!(
            "5b8a899ba1d696bceccd2c1724f158e2af8766e6e490acca2e23ba952adfa7e0",
            "20294686436e38d5a90684b1ce2137902a47a6abccef0d3e6b9a320ef48797dc",
            "6d4ff59c57820f2cc19a7f5836cf53d17aac6cd9cd90d4db7bc479787b115ea3"
        )
    );
    assert!(g.verify(&t.root(), 3, &nf(9)));
    assert!(!g.verify(&t.root(), 3, &nf(8)));
    g.siblings[1][1] ^= 1;
    assert!(!g.verify(&t.root(), 3, &nf(9)));
    assert!(t.prove_gap(&[255; 32]).is_none());
    let empty = Tachyon::build(&[]);
    assert!(empty
        .prove_gap(&[255; 32])
        .unwrap()
        .verify(&empty.root(), 1, &[255; 32]));
}

#[test]
fn compressed_keeper_lean_browser() {
    use smashies_keeper::{http::Router, pir};
    use std::{net::TcpListener, process::Command, sync::mpsc, thread, time::Duration};
    let run = Run::new();
    let db = epoch();
    run.write("records", db.bytes());
    run.write("anchor", &db.root());
    let mut request = b"EPQQ\0".to_vec();
    request.resize(pir::HEADER + 1024, 0);
    assert_eq!(pir::handle_pir_query(&db, &request).unwrap().len(), 1965);
    request[pir::HEADER..pir::HEADER + 4].copy_from_slice(&(P_LS as u32).to_le_bytes());
    assert!(pir::handle_pir_query(&db, &request).is_err());
    assert!(pir::handle_pir_query(&db, &request[1..]).is_err());
    assert!(pir::handle_pir_epoch(&db, &request[..17]).is_err());
    let mut router = Router::default();
    router.epochs.insert(0, db);
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    listener.set_nonblocking(true).unwrap();
    let url = format!("http://{}", listener.local_addr().unwrap());
    let (done, stop) = mpsc::channel();
    let server = thread::spawn(move || {
        while stop.try_recv().is_err() {
            match listener.accept() {
                Ok((stream, _)) => {
                    stream.set_nonblocking(false).unwrap();
                    stream
                        .set_read_timeout(Some(Duration::from_secs(15)))
                        .unwrap();
                    router
                        .handle(&stream, &stream, |_| Err("unexpected relay".into()))
                        .unwrap();
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    thread::sleep(Duration::from_millis(5))
                }
                Err(e) => panic!("{e}"),
            }
        }
    });
    let result = Command::new("node")
        .current_dir(support::root())
        .arg("web/test/keeper_pir.mjs")
        .arg(&run.0)
        .arg(url)
        .status();
    done.send(()).unwrap();
    server.join().unwrap();
    assert!(result.unwrap().success());
    run.cli(&["pir-reply", "records", "request", "lean"]);
    let reply = run.read("reply");
    assert_eq!(&reply[..5], b"EPQR\0");
    assert_eq!(reply.len() - 5, 1960);
    assert_eq!(reply, run.read("lean"));
}

#[test]
fn finalized_pages_and_gap_order() {
    use smashies_keeper::{abi::*, pir};
    use solana_address::Address;
    let vault = Address::new_from_array([13; 32]);
    let sealed = Address::new_from_array([14; 32]);
    let leaves: Vec<_> = (0u32..512).map(|i| sha(&[&i.to_le_bytes()])).collect();
    let partial = Epoch::from_leaves(&leaves[..257], 256).unwrap();
    assert_eq!(
        verify_at(&partial.root(), 511, &partial.bytes()[255 * SHARD_BYTES..]).unwrap(),
        [0; 32]
    );
    let page = Epoch::from_leaves(&leaves, 256).unwrap();
    assert_eq!(page.root(), Epoch::from_leaves(&leaves, 0).unwrap().root());
    assert_eq!(
        verify_at(&page.root(), 256, &page.bytes()[..SHARD_BYTES]).unwrap(),
        leaves[256]
    );
    assert!(verify_at(&page.root(), 0, &page.bytes()[..SHARD_BYTES]).is_err());
    let mut data = vec![0; EPOCH_ROOT_LEN];
    data[..8].copy_from_slice(b"SPLFEPC1");
    data[8..40].copy_from_slice(vault.as_ref());
    data[40] = 3;
    data[48..].copy_from_slice(&page.root());
    assert!(pir::notes(&leaves, 256, 3, vault, sealed, &data).is_ok());
    let mut records = page.bytes().to_vec();
    assert!(pir::archived(records.clone(), 256, 3, vault, sealed, &data).is_ok());
    assert!(pir::archived(records.clone(), 0, 3, vault, sealed, &data).is_err());
    records[EPOCH_BYTES - 1] ^= 1;
    assert!(pir::archived(records, 256, 3, vault, sealed, &data).is_err());
    assert!(pir::notes(&leaves, 256, 4, vault, sealed, &data).is_err());
    let mut data = vec![0; VAULT_DATA_LEN];
    data[..8].copy_from_slice(b"SPLFVLT1");
    data[V_HISTORY + 32..V_HISTORY + 64].copy_from_slice(&page.root());
    assert!(pir::notes(&leaves, 256, 0, vault, vault, &data).is_ok());
    let mut gap = vec![0; TACHYON_LEN];
    gap[..8].copy_from_slice(b"SPLFTCH1");
    gap[8..40].copy_from_slice(vault.as_ref());
    gap[T_SHARD] = 5;
    gap[T_DEPTH] = 1;
    let mut cut = [0; 33];
    cut[0] = 6;
    let mut top = [0; 33];
    top[0] = 1;
    top[32] = 1;
    let l = sha(&[&[TAG_TACHYON], &[0; 33], &cut]);
    let r = sha(&[&[TAG_TACHYON], &cut, &top]);
    let h = sha(&[&[TAG_TACHYON, 1], &l, &r]);
    let root = sha(&[&[TAG_TACHYON, 1], &h, &sha(&[&[TAG_TACHYON]])]);
    gap[T_ACTIVE..T_UNION].copy_from_slice(&root);
    let mut nf = [0; 32];
    nf[0] = 5;
    let db = pir::gaps(&[nf], 0, 5, vault, &gap).unwrap();
    assert_eq!(&db.bytes()[..32], &l);
    assert_eq!(&db.bytes()[SHARD_BYTES..SHARD_BYTES + 32], &r);
    gap[T_ACTIVE] ^= 1;
    assert!(pir::gaps(&[nf], 0, 5, vault, &gap).is_err());
}

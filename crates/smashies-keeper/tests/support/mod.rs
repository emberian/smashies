// SPDX-License-Identifier: AGPL-3.0-only
use solana_keypair::Keypair;
use solana_signer::Signer;
use std::{fs, path::PathBuf, process::Command};

pub fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

pub struct Run(pub PathBuf);
impl Run {
    pub fn new() -> Self {
        let path = root()
            .join("target")
            .join(format!("keeper-test-{}", Keypair::new().pubkey()));
        fs::create_dir(&path).unwrap();
        // Keep a stable executable while the workspace relinks its tools.
        let source = root().join("lean/.lake/build/bin/smashies-cli");
        let mut wait = 0;
        loop {
            match fs::hard_link(&source, path.join("smashies-cli")) {
                Err(e) if e.kind() == std::io::ErrorKind::NotFound && wait < 30 => {
                    std::thread::sleep(std::time::Duration::from_millis(100));
                    wait += 1;
                }
                result => {
                    result.expect("build smashies-cli first");
                    break;
                }
            }
        }
        Self(path)
    }
    pub fn cli_hash(&self) -> [u8; 32] {
        let cli = Command::new("node")
            .args([
                "-e",
                r#"
                const hash = require("node:crypto").createHash("sha256");
                hash.update(require("node:fs").readFileSync(process.argv[1]));
                process.stdout.write(hash.digest());
            "#,
            ])
            .arg(self.0.join("smashies-cli"))
            .output()
            .unwrap();
        assert!(
            cli.status.success(),
            "{}",
            String::from_utf8_lossy(&cli.stderr)
        );
        cli.stdout.try_into().unwrap()
    }
    pub fn cli(&self, args: &[&str]) -> String {
        let output = Command::new(self.0.join("smashies-cli"))
            .args(args)
            .current_dir(&self.0)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8(output.stdout).unwrap()
    }
    pub fn read(&self, file: &str) -> Vec<u8> {
        fs::read(self.0.join(file)).unwrap()
    }
}
impl Drop for Run {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

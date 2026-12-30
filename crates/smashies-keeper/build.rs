// SPDX-License-Identifier: AGPL-3.0-only
//! Import the scalar exports missing from abi.rs and the guest's pinned
//! parameter digests and row boundaries. No network or Lean invocation.
use std::{env, fmt::Write, fs, path::PathBuf};

fn main() {
    let out = PathBuf::from(env::var_os("OUT_DIR").expect("Cargo output directory"));
    let params = "../../web/src/constants.js";
    let guest = "../../target/deploy/smashies.so";
    println!("cargo:rerun-if-changed={params}");
    println!("cargo:rerun-if-changed={guest}");
    let js = fs::read_to_string(params).expect("generate web parameters");
    let scalar = |name: &str| {
        let prefix = format!("export const {name} = ");
        js.lines()
            .find_map(|s| s.strip_prefix(&prefix))
            .and_then(|s| s.strip_suffix(';'))
            .and_then(|s| s.parse::<usize>().ok())
            .unwrap_or_else(|| panic!("missing {name}"))
    };
    let mut code = String::new();
    for (ty, names) in [
        ("usize", "UPLOAD_CHUNK SPLIFF_M SPLIFF_TREE_DEPTH SPLIFF_RING_DEG SPLIFF_STATEMENT_BYTES SPLIFF_MAX_CONE_L1 SPLIFF_KAPPA SPLIFF_NSIS SPLIFF_BLK_RINGS SPLIFF_LEAF_RINGS"),
        ("u8", "TAG_OWNER_PK TAG_STEALTH TAG_TACHYON TAG_MERKLE_NODE NUM_SHIELDED_ASSETS SPLIFF_PROOF_VERSION"),
        ("i64", "P_LS"),
        ("u32", "LOADED_DATA_LIMIT SPLIFF_PROOF_MAGIC_U32"),
    ] {
        for name in names.split_whitespace() {
            writeln!(code, "pub const {name}: {ty} = {};", scalar(name)).unwrap();
        }
    }
    fs::write(out.join("params.rs"), code).unwrap();
    let elf = fs::read(guest).expect("run smashies-emit first");
    assert_eq!(&elf[..6], b"\x7fELF\x02\x01");
    let word =
        |offset: usize| u64::from_le_bytes(elf[offset..offset + 8].try_into().unwrap()) as usize;
    let ph = word(32);
    assert_eq!(
        &elf[ph..ph + 8],
        &[1, 0, 0, 0, 4, 0, 0, 0],
        "expected read-only PT_LOAD"
    );
    let start = word(ph + 8) + 32 * (scalar("SPLIFF_TREE_DEPTH") + 1);
    let end = start + 64 + (scalar("SPLIFF_M") + 1) * 4;
    assert!(end <= word(ph + 8) + word(ph + 32));
    fs::write(out.join("pins.bin"), &elf[start..end]).unwrap();
}

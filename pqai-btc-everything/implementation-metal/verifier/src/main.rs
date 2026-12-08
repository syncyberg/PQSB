//! Many script checks through Bitcoin Core's consensus library, one per line.
//!
//! Reads lines `<scriptPubKey hex> <amount in satoshi> <spending transaction hex> <input index>` from standard
//! input and prints `1` or `0` for each: whether that input passes script verification with every consensus
//! flag before Taproot (P2SH, DERSIG, NULLDUMMY, CHECKLOCKTIMEVERIFY, CHECKSEQUENCEVERIFY, WITNESS). No relay
//! rule is applied. `qsb2/check.py` runs it.
use bitcoinconsensus::{verify_with_flags, VERIFY_ALL_PRE_TAPROOT};
use std::io::{self, BufRead, Write};

fn main() {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = stdout.lock();
    for line in stdin.lock().lines() {
        let line = line.expect("read");
        let parts: Vec<&str> = line.split_whitespace().collect();
        if parts.len() != 4 {
            writeln!(out, "?").unwrap();
            out.flush().unwrap();
            continue;
        }
        let spk = hex::decode(parts[0]).expect("scriptPubKey hex");
        let amount: u64 = parts[1].parse().expect("amount");
        let tx = hex::decode(parts[2]).expect("transaction hex");
        let index: usize = parts[3].parse().expect("input index");
        let ok = verify_with_flags(&spk, amount, &tx, None, index, VERIFY_ALL_PRE_TAPROOT).is_ok();
        writeln!(out, "{}", if ok { 1 } else { 0 }).unwrap();
        out.flush().unwrap();
    }
}

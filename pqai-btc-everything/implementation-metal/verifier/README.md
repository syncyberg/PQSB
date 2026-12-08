# verifier

Bitcoin Core's consensus library (libbitcoinconsensus, through the `bitcoinconsensus` crate) on spends, with every
consensus rule before Taproot: P2SH, DERSIG, NULLDUMMY, CHECKLOCKTIMEVERIFY, CHECKSEQUENCEVERIFY and WITNESS. No
relay rule is applied.

```sh
cd verifier && cargo build --release
echo "SCRIPTPUBKEY_HEX AMOUNT SPENDING_TX_HEX INPUT_INDEX" | ./target/release/qsb_verify     # prints 1 or 0
```

It reads one input to check per line and prints `1` or `0` for each. `qsb2/check.py` runs it.

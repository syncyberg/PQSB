# Security: the figures and what they assume

## The figures

| | signer | forger, classical |
|---|---|---|
| P2WSH lock, clamped | 2^38.23 tries a spend | at most 2^-80.195 a try with the openings of one spend |
| P2WSH lock, levels 64 to 92 | 2^21.89 to 2^49.22 | at most 2^-64.21 to 2^-92.53 a try |
| legacy lock with four components, levels 92 to 140 | 2^19.80 to 2^41.27 | at most 2^-92.00 to 2^-140.00 a try |

The levels are in [`p2wsh.md`](p2wsh.md) and [`legacy.md`](legacy.md). The P2WSH bound is for positions that share
digests:

```
alpha <= h! prod p_i + sum_i (h)_i (prod_{j<i} p_j) Delta_i
```

with p_i the chance of T within D_i bytes and Δ_i the correction for other signatures: a T with another first
number, or another hash type. Δ is 2^-90.197 at 58 bytes and 2^-82.304 at 59. For the clamped lock the two terms are 2^-80.209 and 2^-86.875. Each level applies the same bound
to its own lengths.

The legacy lock has four pairs of digests, one for each component, and the eight digests are distinct, so in the
random-oracle model the pairs are independent. Each component has its own vector of scalars, and after a spend each has
one subset of the list (the selections and the openings of different depths, in [`legacy.md`](legacy.md)). The bound
for independent pairs then gives alpha <= prod (p_D + Delta_D), with no factor for assignments. That the selections
are bound this way is an argument, tried by the tests; this script has no machine-checked proof.

Q tries succeed with chance at most Q · α. All the figures are recomputed by `python3 -m qsb2 count` and checked by
`tests/run.py`.

## What they assume

* **Digests.** The digests of different transactions behave as independent uniform numbers, as random oracles
  would. Script hashes the transaction; the signer and the forger can only try transactions.
* **Commitments.** HASH160 cannot be inverted, and no second preimage is found. Every opening has more than 2^200
  values of its own, so guessing one is no easier than inverting the hash.
* **Bitcoin's rules.** The script runs as Bitcoin Core runs it. `verifier/` checks spends against Bitcoin Core's
  consensus library; the tests check spends on a regtest node.
* **One use.** A lock is spent once. A second, different spend shows more openings, and the bound is for one.
* **Fresh secrets.** Every lock draws its own. Openings used in two locks would weaken both.

Not assumed: that elliptic-curve discrete logarithms are hard. ECDSA is used for its algebra only.

## The ordinary signature

The P2WSH lock ends with an ordinary ECDSA signature, from a key drawn for that lock. Against a classical attacker
it holds as any Bitcoin key does, so the lock is at least as strong as an ordinary address. A quantum computer can
recover the key, but only once the spend shows it: the script sits behind the address's hash until then. It must
then also forge the positions, at the level's bound a try (2^-80.195 for the clamped lock), before the spend is mined.

The legacy lock checks an ordinary co-signature first, also from a key drawn for that lock. Its script is the bare
output, so the key is public from the funding on: against a quantum computer the co-signature adds nothing, and the
lock rests on its four components.

## What is not covered

* **Machine-checked proofs.** Not in this repository yet; they will be added.
* **A quantum search.** Grover's algorithm speeds a search quadratically but runs its steps one after another; the
  figures above are classical.
* **The time a forger has.** A forgery has to be found between the spend's broadcast and its block, unless miners
  delay or reorganise. The figures are per try and do not depend on that time.

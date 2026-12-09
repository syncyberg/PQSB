/- The canonical nine-query byte domain fits uniformly for every commitment
pool. This derives the final structural bound from the existing public-key
length limit and raw-transaction domain size, without an oracle premise. -/
import PQSBImprove.Sighash.CanonicalFields
import PQSBImprove.Sighash.Bounds

namespace PQSBImprove.Security.CanonicalDomainBound
open Selection Segwit Sighash CanonicalFields

/-- Even the complete script suffix has fewer than 10000 bytes; its
CompactSize prefix adds at most three bytes to the 156 fixed BIP143 bytes. -/
theorem block_bound (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (pubFits : pub.length ≤ 75) : blockBound pool first pub ≤ 10158 := by
  have script := Sighash.fullBytes_length_lt pool first pub pubFits
  have widthBound := compactWidth_mono (Nat.le_of_lt script)
  have width : compactWidth 10000 = 3 := by decide +kernel
  rw [width] at widthBound
  unfold blockBound
  omega

/-- The raw verifier's already required four-million-byte domain suffices
uniformly over all generated public pools and all supported levels. -/
theorem fits {bound : Nat} (large : 4000000 ≤ bound) (first : Nat) (pub : Bytes)
    (pubFits : pub.length ≤ 75) : ∀ pool, blockBound pool first pub ≤ bound := by
  intro pool
  exact (block_bound pool first pub pubFits).trans (by omega)

end PQSBImprove.Security.CanonicalDomainBound

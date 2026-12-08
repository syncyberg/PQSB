/- Source-shaped prefix-copy hashing used by the pinned Python signer.
For each sequence value the signer rebuilds a SHA state from the BIP143
preimage excluding its last eight bytes, then copies that state for each
little-endian (locktime, SIGHASH_ALL) suffix. A second SHA hashes the first
digest. This module connects that arrangement to concrete compression-based
StreamingSHA256 and the existing complete BIP143/Hash.hash256 definitions.

The correspondence is for these explicit bytes and value-copy operations.
Extraction of Python source, struct packing, mutable hashlib objects, and
the native hashlib/runtime/compiler implementation remain external. -/
import PQSBImprove.Hash.StreamingSHA256
import PQSBImprove.Sighash.NonceSeparation

namespace PQSBImprove.Generator.IncrementalSigningHash
open Selection Sighash Hash.StreamingSHA256

/-- The first eight BIP143 fields, ending before the locktime. -/
def prefixBytes (hash : Hash256) (context : Context) (script : Bytes) : Bytes :=
  littleEndian 4 context.tx.version.toNat ++ List.ofFn (prevoutsHash hash context.tx 1) ++
  List.ofFn (sequenceHash hash context.tx 1) ++ context.input.previous.bytes ++
  serializedScript script ++ littleEndian 8 context.amount.toNat ++
  littleEndian 4 context.input.sequence.toNat ++ List.ofFn (outputsHash hash context 1)

/-- Explicit little-endian serialization corresponding to the two 32-bit
fields appended by the source signing loop. -/
def suffixBytes (locktime : UInt32) : Bytes := littleEndian 4 locktime.toNat ++ littleEndian 4 1

@[simp] theorem suffixBytes_length (locktime : UInt32) : (suffixBytes locktime).length = 8 := by
  simp [suffixBytes]

theorem preimage_split (hash : Hash256) (context : Context) (script : Bytes) :
    preimage hash context script 1 = prefixBytes hash context script ++ suffixBytes context.tx.locktime := by
  simp [preimage, preimageFields, prefixBytes, suffixBytes, List.append_assoc]

/-- This is the actual source slice `bip143_preimage(... )[:-8]`. -/
theorem source_prefix_slice (hash : Hash256) (context : Context) (script : Bytes) :
    (preimage hash context script 1).take ((preimage hash context script 1).length - 8) =
      prefixBytes hash context script := by
  rw [preimage_split]
  simp only [List.length_append, suffixBytes_length, Nat.add_sub_cancel, List.take_left]

/-- A changed sequence rebuilds the prefix, including its aggregate
sequence hash. For that fixed sequence only the final locktime varies. -/
theorem prefix_locktime (hash : Hash256) (context : Context) (sequence left right : UInt32)
    (script : Bytes) :
    prefixBytes hash (context.withNonce sequence left) script =
      prefixBytes hash (context.withNonce sequence right) script := by
  simp [prefixBytes, Context.withNonce, Context.input, outputsHash, prevoutsHash, sequenceHash]

def savedState (context : Context) (sequence : UInt32) (script : Bytes) : State :=
  update initial (prefixBytes Hash.hash256 (context.withNonce sequence context.tx.locktime) script)

def firstDigest (context : Context) (sequence locktime : UInt32) (script : Bytes) : Bytes :=
  finish (update (copy (savedState context sequence script)) (suffixBytes locktime))

def digest (context : Context) (sequence locktime : UInt32) (script : Bytes) : Fin 32 → UInt8 :=
  Hash.sha256 (firstDigest context sequence locktime script)

/-- The saved object contains the actual concrete compression accumulator
and residual buffer for the source's exact truncated preimage. -/
theorem savedState_represents (context : Context) (sequence : UInt32) (script : Bytes) :
    Represents (savedState context sequence script)
      ((preimage Hash.hash256 (context.withNonce sequence context.tx.locktime) script 1).take
        ((preimage Hash.hash256 (context.withNonce sequence context.tx.locktime) script 1).length - 8)) := by
  rw [source_prefix_slice]
  unfold savedState
  have represented := update_represents initial_represents
    (prefixBytes Hash.hash256 (context.withNonce sequence context.tx.locktime) script)
  rw [List.nil_append] at represented
  exact represented

/-- Copy/update/finalize computes the complete first SHA for the same
selected sequence, locktime, scriptCode, amount and transaction context. -/
theorem firstDigest_eq (context : Context) (sequence locktime : UInt32) (script : Bytes) :
    firstDigest context sequence locktime script =
      Hash.SHA256.digestBytes (preimage Hash.hash256 (context.withNonce sequence locktime) script 1) := by
  unfold firstDigest
  have represented : Represents (copy (savedState context sequence script))
      (prefixBytes Hash.hash256 (context.withNonce sequence locktime) script) := by
    apply copied_represents
    have saved := savedState_represents context sequence script
    rw [source_prefix_slice, prefix_locktime Hash.hash256 context sequence context.tx.locktime locktime script] at saved
    exact saved
  have complete := finish_eq (update_represents represented (suffixBytes locktime))
  have assembled : prefixBytes Hash.hash256 (context.withNonce sequence locktime) script ++ suffixBytes locktime =
      preimage Hash.hash256 (context.withNonce sequence locktime) script 1 := by
    simpa only [Context.withNonce_locktime] using
      (preimage_split Hash.hash256 (context.withNonce sequence locktime) script).symm
  rw [assembled] at complete
  exact complete

/-- Concrete double SHA equality, including the source's second SHA call. -/
theorem digest_eq (context : Context) (sequence locktime : UInt32) (script : Bytes) :
    digest context sequence locktime script =
      Hash.hash256 (preimage Hash.hash256 (context.withNonce sequence locktime) script 1) := by
  unfold digest
  rw [firstDigest_eq]
  rfl

/-- Two locktime branches share only an immutable saved prefix state.
Each result is the corresponding complete BIP143 digest. -/
theorem copied_locktimes (context : Context) (sequence left right : UInt32) (script : Bytes) :
    digest context sequence left script = Sighash.digest Hash.hash256 (context.withNonce sequence left) script 1 ∧
    digest context sequence right script = Sighash.digest Hash.hash256 (context.withNonce sequence right) script 1 := by
  simp only [Sighash.digest]
  exact ⟨digest_eq context sequence left script, digest_eq context sequence right script⟩

end PQSBImprove.Generator.IncrementalSigningHash

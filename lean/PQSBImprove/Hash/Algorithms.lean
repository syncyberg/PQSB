/- Fixed-width concrete Bitcoin hash functions from the reference algorithms.
No collision, preimage, or random-oracle property is asserted here. -/
module
public import PQSBImprove.Hash.SHA256
public import PQSBImprove.Hash.RIPEMD160

@[expose] public section
namespace PQSBImprove.Hash
open Selection

def sha256 (bytes : Bytes) : Fin 32 → UInt8 :=
  let encoded := SHA256.digestBytes bytes
  fun i => encoded[i.val]'(by simpa only [encoded, SHA256.digestBytes_length] using i.isLt)

def ripemd160 (bytes : Bytes) : Fin 20 → UInt8 :=
  let encoded := RIPEMD160.digestBytes bytes
  fun i => encoded[i.val]'(by simpa only [encoded, RIPEMD160.digestBytes_length] using i.isLt)

def hash256 (bytes : Bytes) : Fin 32 → UInt8 := sha256 (SHA256.digestBytes bytes)
def hash160 (bytes : Bytes) : Fin 20 → UInt8 := ripemd160 (SHA256.digestBytes bytes)

/-- OP_HASH160 is selected by true; OP_RIPEMD160 by false, as in the existing
selection/gate semantics. The two operations are fixed concrete algorithms. -/
def scriptHash (isHash160 : Bool) (bytes : Bytes) : Fin 20 → UInt8 :=
  if isHash160 then hash160 bytes else ripemd160 bytes

theorem sha256_bytes (bytes : Bytes) : List.ofFn (sha256 bytes) = SHA256.digestBytes bytes := by
  apply List.ext_getElem
  · simp
  · intro i hleft hright
    rw [List.getElem_ofFn]
    rfl

theorem ripemd160_bytes (bytes : Bytes) : List.ofFn (ripemd160 bytes) = RIPEMD160.digestBytes bytes := by
  apply List.ext_getElem
  · simp
  · intro i hleft hright
    rw [List.getElem_ofFn]
    rfl

theorem hash256_bytes (bytes : Bytes) :
    List.ofFn (hash256 bytes) = SHA256.digestBytes (SHA256.digestBytes bytes) := sha256_bytes _

theorem hash160_bytes (bytes : Bytes) :
    List.ofFn (hash160 bytes) = RIPEMD160.digestBytes (SHA256.digestBytes bytes) := ripemd160_bytes _

theorem scriptHash_true (bytes : Bytes) : scriptHash true bytes = hash160 bytes := rfl
theorem scriptHash_false (bytes : Bytes) : scriptHash false bytes = ripemd160 bytes := rfl

end PQSBImprove.Hash

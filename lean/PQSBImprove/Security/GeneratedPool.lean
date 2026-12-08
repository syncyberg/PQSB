/- Honest generated roots have exactly 60 bytes. Their SHA reads are outer
queries of the lazy simulator, so the complete key-loading computation uses
alpha only. RIPEMD160 then determines the tags' terminal commitments without
reading beta or the flat SHA256d table. This supplies actual pool locality
before a pool-dependent canonical block partition is chosen. -/
import PQSBImprove.Security.DeferredPrivateTables
import PQSBImprove.Generator.ReferenceKeys
import PQSBImprove.Sighash.CanonicalFields

namespace PQSBImprove.Security.GeneratedPool
open OracleComp OracleSpec LazyDoubleHash LazyDoubleHashFlat DeferredPrivateTables
open Selection Segwit TypedHashChain ByteDoubleHash Generator

section Scan
variable {Outer Middle : Type} [DecidableEq Outer] [DecidableEq Middle]

def scan : List Outer → OracleComp (spec Outer Middle) (List Middle)
  | [] => pure []
  | input :: rest => do
      let value ← (spec Outer Middle).query (.inl input)
      let values ← scan rest
      pure (value :: values)

def run (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (inputs : List Outer) (cache : Cache Outer Middle) : List Middle × Cache Outer Middle :=
  (simulateQ (answer alpha beta flat) (scan inputs)).run cache

theorem run_nil (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (cache : Cache Outer Middle) : run alpha beta flat [] cache = ([], cache) := rfl

theorem run_cons (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (input : Outer) (rest : List Outer) (cache : Cache Outer Middle) :
    run alpha beta flat (input :: rest) cache =
      let step := (answer alpha beta flat (.inl input)).run cache
      let tail := run alpha beta flat rest step.2
      (step.1 :: tail.1, tail.2) := by
  simp only [run, scan, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
    StateT.run_bind, StateT.run_pure]
  rfl

/-- The complete returned list and cache are independent of both later
hash tables, even if first-layer collisions set the failed flag. -/
theorem independent (alpha : Outer → Middle) (beta beta' : Middle → Middle)
    (flat flat' : Outer → Middle) (inputs : List Outer) (cache : Cache Outer Middle) :
    run alpha beta flat inputs cache = run alpha beta' flat' inputs cache := by
  induction inputs generalizing cache with
  | nil => rfl
  | cons input rest ih =>
    rw [run_cons, run_cons]
    have same : (answer alpha beta flat (.inl input)).run cache =
        (answer alpha beta' flat' (.inl input)).run cache := rfl
    rw [same]
    dsimp only
    rw [ih]

theorem values (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (inputs : List Outer) (cache : Cache Outer Middle) (valid : Consistent alpha beta flat cache) :
    (run alpha beta flat inputs cache).1 = inputs.map alpha := by
  induction inputs generalizing cache with
  | nil => rfl
  | cons input rest ih =>
    rw [run_cons]
    dsimp only
    rw [ih _ (answer_consistent alpha beta flat (.inl input) cache valid),
      answer_value alpha beta flat (.inl input) cache valid]
    rfl

end Scan

def rawScan {bound : Nat} : List (ByteDoubleHash.Input bound) → OracleComp (byteSpec bound) (List Middle)
  | [] => pure []
  | input :: rest => do
      let value ← (byteSpec bound).query input
      let values ← rawScan rest
      pure (value :: values)

/-- Relabel the actual raw SHA accesses; the generated roots are never
replaced by a synthetic outer digest address. -/
theorem compile_rawScan {bound : Nat} (enough : 32 ≤ bound) (inputs : List (Outside32 bound)) :
    compile bound enough (rawScan (inputs.map Subtype.val)) = scan inputs := by
  induction inputs with
  | nil => rfl
  | cons input rest ih =>
    simp only [List.map_cons, rawScan, scan, compile, simulateQ_bind, simulateQ_spec_query,
      simulateQ_pure, ByteDoubleHash.route]
    rw [queryEquiv_outside bound enough input]
    congr 1
    funext value
    congr 1

def root {bound : Nat} (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (index : Fin 113) : Outside32 bound :=
  ⟨ofBytes (ReferenceKeys.references cells offsets index).bytes
    (by rw [ReferenceKeys.references_bytes_length]; exact enough),
    by simp only [bytes_ofBytes, ReferenceKeys.references_bytes_length]; decide⟩

@[simp] theorem root_bytes {bound : Nat} (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (index : Fin 113) :
    bytes (root enough cells offsets index).val = (ReferenceKeys.references cells offsets index).bytes := rfl

def tags {bound : Nat} (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (alpha : Outside32 bound → Middle) : Fin 113 → Middle :=
  fun index => alpha (root enough cells offsets index)

def pool {bound : Nat} (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (alpha : Outside32 bound → Middle)
    (ripemd : Bytes → Fin 20 → UInt8) : Bytecode.CommitmentPool :=
  fun index => ripemd (List.ofFn (tags enough cells offsets alpha index))

/-- Actual ordered root queries produce precisely the alpha-derived tags.
Repeats are retained, and there is no good-cache or collision-free premise. -/
theorem generated_tags {bound : Nat} (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle) :
    (run alpha beta flat (List.ofFn (root enough cells offsets)) (empty _ _)).1 =
      List.ofFn (tags enough cells offsets alpha) := by
  rw [values alpha beta flat _ _ (consistent_empty alpha beta flat)]
  rw [List.map_ofFn]
  rfl

/-- The ordered terminal commitments are the actual RIPEMD160 images of
those SHA replies. No flat or unowned-inner table enters the pool. -/
theorem generated_pool {bound : Nat} (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (alpha : Outside32 bound → Middle)
    (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (ripemd : Bytes → Fin 20 → UInt8) :
    ((run alpha beta flat (List.ofFn (root enough cells offsets)) (empty _ _)).1.map
      (fun value => ripemd (List.ofFn value))) = List.ofFn (pool enough cells offsets alpha ripemd) := by
  rw [generated_tags, List.map_ofFn]
  rfl

/-- The canonical ALL byte family is disjoint from every honest generated
root, for any pool label and gate. This follows from actual 60-byte DER roots
and the proved ALL serialization length, not a domain-separation convention. -/
theorem root_ne_canonical {bound : Nat} (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (index : Fin 113)
    (commitments : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fields : Sighash.CanonicalFields.Fields) (gate : Fin 9) :
    bytes (root enough cells offsets index).val ≠
      Sighash.CanonicalFields.block commitments first pub fields gate := by
  intro equal
  have sizes := congrArg List.length equal
  rw [root_bytes, ReferenceKeys.references_bytes_length, Sighash.CanonicalFields.block] at sizes
  have bound := Sighash.CanonicalFields.message_length fields
    (Sighash.actualGateContext commitments first pub gate) 1
  rw [bound] at sizes
  omega

end PQSBImprove.Security.GeneratedPool

/- Exactly32-byte component inputs follow two inner SHA accesses.
Their flat-table dependencies come from the owner of the original32-byte
value and the owner of its actual first reply, not from an outer byte cell
at the original input. The fixed-cache locality lemma makes these aliases
explicit; it does not assert that caches agree between whole resampled runs
or bound the probability of an owner alias. -/
import PQSBImprove.Security.FlatAgreement
import PQSBImprove.Sighash.ComponentDependencies

namespace PQSBImprove.Security.InnerDigestRouting
open Selection Sighash ContextBinding OracleComp OracleSpec
open LazyDoubleHash LazyDoubleHashFlat FlatAgreement

section Generic
variable {Outer Middle : Type} [DecidableEq Outer] [DecidableEq Middle] [SampleableType Middle]

def inner (input : Middle) : OracleComp (spec Outer Middle) Middle := do
  let value ← (spec Outer Middle).query (.inr input)
  (spec Outer Middle).query (.inr value)

omit [DecidableEq Outer] [DecidableEq Middle] [SampleableType Middle] in
theorem inner_eval (input : Middle) (table : Outer ⊕ Middle → Middle) :
    evalWithAnswerFn (QueryImpl.ofFn table) (inner input) = table (.inr (table (.inr input))) := by
  simp [inner]

omit [DecidableEq Outer] [DecidableEq Middle] [SampleableType Middle] in
theorem inner_log (input : Middle) (table : Outer ⊕ Middle → Middle) :
    tableQueryLog (inner input) table =
      [⟨.inr input, table (.inr input)⟩, ⟨.inr (table (.inr input)), table (.inr (table (.inr input)))⟩] := by
  simp only [inner, tableQueryLog_query_bind, tableQueryLog_query]

omit [DecidableEq Outer] [DecidableEq Middle] [SampleableType Middle] in
theorem inner_budget (input : Middle) : IsTotalQueryBound (inner (Outer := Outer) input) 2 := by
  simp [inner, IsTotalQueryBound]

/-- Inner queries do not allocate first-layer owners, including on a bad
cache. This concerns actual state transitions, not a distribution claim. -/
theorem second_owner (table : Outer → Middle) (input : Middle) (cache : Cache Outer Middle)
    (result : Middle × Cache Outer Middle)
    (present : result ∈ support ((fixed table (.inr input)).run cache)) :
    result.2.owner = cache.owner := by
  rw [fixed_second] at present
  cases owner : cache.owner input with
  | none =>
    rw [owner] at present
    cases found : cache.second input with
    | some value =>
      simp only [realSecond, found, mem_support_pure_iff] at present
      subst result
      rfl
    | none =>
      simp only [realSecond, found, support_map, Set.mem_image] at present
      obtain ⟨value, _, same⟩ := present
      subst result
      rfl
  | some outer =>
    rw [owner] at present
    cases found : cache.flat outer with
    | some value =>
      simp only [found, mem_support_pure_iff] at present
      subst result
      rfl
    | none =>
      simp only [found, mem_support_pure_iff] at present
      subst result
      rfl

/-- From a fixed cache, a single inner access only consults its assigned
owner's flat cell. Unowned and already cached routes require no table value. -/
theorem second_congr (left right : Outer → Middle) (input : Middle) (cache : Cache Outer Middle)
    (same : ∀ outer, cache.owner input = some outer → left outer = right outer) :
    (fixed left (.inr input)).run cache = (fixed right (.inr input)).run cache := by
  rw [fixed_second, fixed_second]
  cases owner : cache.owner input with
  | none => rfl
  | some outer => simp only [same outer owner]

def OwnerIn (cache : Cache Outer Middle) (input : Middle) (changed : Set Outer) : Prop :=
  ∃ outer ∈ changed, cache.owner input = some outer

/-- Pointwise owner aliases for the two original inner addresses. -/
def AliasAt (cache : Cache Outer Middle) (input firstReply : Middle) (changed : Set Outer) : Prop :=
  OwnerIn cache input changed ∨ OwnerIn cache firstReply changed

/-- A possible alias across the support of the first step. This existential
support property is used only for exact distributional locality; it is not a
per-run bad-event probability or a smallness claim. -/
def PotentialAlias (table : Outer → Middle) (cache : Cache Outer Middle) (input : Middle)
    (changed : Set Outer) : Prop :=
  OwnerIn cache input changed ∨
    ∃ first ∈ support ((fixed table (.inr input)).run cache), OwnerIn cache first.1 changed

theorem run_inner (table : Outer → Middle) (cache : Cache Outer Middle) (input : Middle) :
    (simulateQ (fixed table) (inner input)).run cache =
      (do let first ← (fixed table (.inr input)).run cache
          (fixed table (.inr first.1)).run first.2) := by
  simp only [inner, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]

/-- The actual intermediate reply and cache are recoverable from every
supported inner-digest execution. Both queries retain the original owner
map; their aliases can therefore be stated using that same map. -/
theorem inner_run_witness (table : Outer → Middle) (cache : Cache Outer Middle) (input : Middle)
    (result : Middle × Cache Outer Middle)
    (present : result ∈ support ((simulateQ (fixed table) (inner input)).run cache)) :
    ∃ first ∈ support ((fixed table (.inr input)).run cache),
      result ∈ support ((fixed table (.inr first.1)).run first.2) ∧
      first.2.owner = cache.owner ∧ result.2.owner = cache.owner := by
  rw [run_inner, mem_support_bind_iff] at present
  obtain ⟨first, head, tail⟩ := present
  have firstOwner := second_owner table input cache first head
  exact ⟨first, head, tail, firstOwner, (second_owner table first.1 first.2 result tail).trans firstOwner⟩

/-- Exact distributional locality with a common initial cache. Whole-run
resampling must still justify that shared-cache premise or expose its own
cache/owner differences; this lemma does not assume it automatically. -/
theorem inner_stable (left right : Outer → Middle) (cache : Cache Outer Middle)
    (input : Middle) (changed : Set Outer)
    (outside : ∀ outer, outer ∉ changed → left outer = right outer)
    (absent : ¬ PotentialAlias left cache input changed) :
    (simulateQ (fixed left) (inner input)).run cache =ᵈ
      (simulateQ (fixed right) (inner input)).run cache := by
  have firstEq := second_congr left right input cache (fun outer owner =>
    outside outer (fun member => absent (Or.inl ⟨outer, member, owner⟩)))
  rw [run_inner, run_inner, ← firstEq]
  apply EvalDistEq.bind_congr_of_support
  intro first present
  have owners := second_owner left input cache first present
  have same := second_congr left right first.1 first.2 (fun outer owner =>
    outside outer (fun member => absent (Or.inr ⟨first, present,
      outer, member, by rw [← owners]; exact owner⟩)))
  rw [same]

end Generic

section Bytes
open TypedHashChain ByteDoubleHash

/-- A32-byte raw input is exactly the encoded middle value recovered from
those same bytes. Its double digest is two inner accesses, never an outer
query at a fabricated non32-byte input. -/
theorem compile_encoded {bound : Nat} (enough : 32 ≤ bound) (input : Middle) :
    compile bound enough (ByteDoubleHash.digest enough (encoded enough input)) =
      inner (Outer := Outside32 bound) input := by
  simp only [compile, ByteDoubleHash.digest, inner, simulateQ_bind, simulateQ_spec_query, route]
  rw [queryEquiv_encoded bound enough input]
  congr 1
  funext value
  rw [queryEquiv_encoded bound enough value]

theorem compile_length32 {bound : Nat} (enough : 32 ≤ bound) (input : Input bound)
    (length : (bytes input).length = 32) :
    compile bound enough (ByteDoubleHash.digest enough input) =
      inner (Outer := Outside32 bound) (decode32 input length) := by
  have encodedEq : encoded enough (decode32 input length) = input := by
    apply bytes_injective
    exact encode_decode32 input length
  exact (congrArg (fun value => compile bound enough (ByteDoubleHash.digest enough value)) encodedEq).symm.trans
    (compile_encoded enough _)

theorem prevouts_not32 (tx : Sighash.Transaction) : (prevoutBytes tx).length ≠ 32 := by
  have length : (prevoutBytes tx).length = 36 * tx.inputs.length := by
    simp [prevoutBytes, List.length_flatMap, Nat.mul_comm]
  omega

theorem sequences_length32 (tx : Sighash.Transaction) :
    (sequenceBytes tx).length = 32 ↔ tx.inputs.length = 8 := by
  have length : (sequenceBytes tx).length = 4 * tx.inputs.length := by
    simp [sequenceBytes, List.length_flatMap, Nat.mul_comm]
  omega

/-- Output serialization can really enter the inner domain. This example
does not impose a policy or output-script restriction on arbitrary spends. -/
theorem output_length32 :
    (Output.bytes ⟨0, List.replicate 23 (0 : UInt8)⟩).length = 32 := by
  simp [Output.bytes_length, compactWidth]

end Bytes
end PQSBImprove.Security.InnerDigestRouting

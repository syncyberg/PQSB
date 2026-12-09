/- Successful mutable source nonce search constructs a valid witness at
its actual returned transaction fields. All nine candidate digests are the
same deterministic BIP143 function evaluated at each scheduled context.
The selected attempt remains in the consumed prefix; finite ordinary RFC
success is retained and no search/foreign-runtime termination is asserted. -/
import PQSBImprove.Generator.SearchWitness
import PQSBImprove.Generator.MutableNonceSearch

namespace PQSBImprove.Generator.MutableSearchWitness
open Selection Encoding Curve Segwit KeyMaterial UniqueSigning Sighash

/-- The actual deterministic nine-message block at every production nonce. -/
def blocks (hash : Hash256) (base : Context) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) : NonceSchedule.Attempt → NonceSearch.Block :=
  fun attempt => SearchWitness.block hash (NonceSchedule.context base attempt) pool first pub

def search (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (hash : Hash256) (base : Context) (first : Nat) (pub : Bytes)
    (strict : Fin 8) (limit : Option Nat) :=
  MutableNonceSearch.search cells offsets (gateLimit first) strict limit
    (blocks hash base (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub)
    (MutableNonceSearch.State.ofContext base)

def finalContext (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (hash : Hash256) (base : Context) (first : Nat) (pub : Bytes)
    (strict : Fin 8) (limit : Option Nat) : Context :=
  (search cells offsets hash base first pub strict limit).2.apply base

attribute [local irreducible] search finalContext SearchWitness.Produced SourceIntegerSign.bytes

/-- The exact successful consumed attempt supplies the checks at the final
mutable state. This does not substitute the last nonce on exhaustion. -/
theorem selected (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (hash : Hash256) (base : Context) (first : Nat) (pub : Bytes)
    (strict : Fin 8) (limit : Option Nat) (output : List Candidate)
    (number : Nat) (consumed : List NonceSchedule.Attempt)
    (found : (search cells offsets hash base first pub strict limit).1 = .success output number consumed) :
    ∃ attempt ∈ consumed,
      finalContext cells offsets hash base first pub strict limit = NonceSchedule.context base attempt ∧
      NonceSearch.preFilteredAttempt cells offsets (gateLimit first) strict
        (SearchWitness.block hash (finalContext cells offsets hash base first pub strict limit)
          (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub) = some output := by
  obtain ⟨attempt, member, accepted, contextEq⟩ := MutableNonceSearch.search_success_context
    cells offsets (gateLimit first) strict limit
    (blocks hash base (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub)
    base output number consumed (by simpa only [search] using found)
  have same : finalContext cells offsets hash base first pub strict limit = NonceSchedule.context base attempt := by
    simpa only [finalContext, search] using contextEq
  refine ⟨attempt, member, same, ?_⟩
  rw [same]
  exact accepted

/-- No caller chooses correct candidate checks, frames, plan or witness.
The successful source search and finite ordinary signature supply them at
exactly the returned selected-input sequence and locktime. -/
theorem complete (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (hash : Hash256) (base : Context) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (pub : Bytes) (strict : Fin 8) (limit : Option Nat) (output : List Candidate)
    (number : Nat) (consumed : List NonceSchedule.Attempt) (oldLeft : Option Nat)
    (found : (search cells offsets hash base first pub strict limit).1 = .success output number consumed)
    {fuel secret : Nat} {ordinary : Bytes} (range : 0 < secret ∧ secret < scalarOrder)
    (signed : SourceIntegerSign.bytes fuel secret
      (unsigned (digestBytes hash (finalContext cells offsets hash base first pub strict limit)
        (actualGateContext (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub 8) 1)) 1 =
      some (ordinary, pub)) :
    ∃ attempt ∈ consumed,
      finalContext cells offsets hash base first pub strict limit = NonceSchedule.context base attempt ∧
      SearchWitness.Produced cells offsets hash (finalContext cells offsets hash base first pub strict limit)
        first pub ordinary oldLeft output := by
  obtain ⟨attempt, member, contextEq, checked⟩ := selected cells offsets hash base first pub strict limit output number consumed found
  exact ⟨attempt, member, contextEq, SearchWitness.prefiltered_complete cells offsets hash _ supported
    strict output oldLeft range signed checked⟩

/-- Unchanged non-nonce fields remain those of the actual original context;
this includes the selected UTXO amount and selected input position. -/
theorem other_fields (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (hash : Hash256) (base : Context) (first : Nat) (pub : Bytes)
    (strict : Fin 8) (limit : Option Nat) :
    let actual := finalContext cells offsets hash base first pub strict limit
    actual.input.previous = base.input.previous ∧ actual.inputIndex.val = base.inputIndex.val ∧
      actual.amount = base.amount ∧ actual.tx.outputs = base.tx.outputs ∧ actual.tx.version = base.tx.version :=
  by
    unfold finalContext
    exact MutableNonceSearch.applied_other_fields
      (search cells offsets hash base first pub strict limit).2 base

end PQSBImprove.Generator.MutableSearchWitness

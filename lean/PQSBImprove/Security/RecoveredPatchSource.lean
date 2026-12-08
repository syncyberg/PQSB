/- Relate the exact sources reconstructed from an original public patched
execution and its restored block execution. Equal presence/ownership shadows
and actual cache consistency determine every cached reply. Selected inner
cells are already present, so the public raw patch equals the restored source
even at arbitrary 32-byte forged opening inputs. -/
import PQSBImprove.Security.PublicPatchPreparation
import PQSBImprove.Security.RecoveredOfferedRequests

namespace PQSBImprove.Security.RecoveredPatchSource
open OracleComp OracleSpec LazyDoubleHash DeferredPrivateTables RoutingSafety
open LocalPatchCache RestoredPostCache

section Generic
variable {Outer Middle : Type} [DecidableEq Outer] [DecidableEq Middle]

omit [DecidableEq Outer] [DecidableEq Middle] in
private theorem cache_ext (left right : Cache Outer Middle)
    (firstEq : left.first = right.first) (ownerEq : left.owner = right.owner)
    (secondEq : left.second = right.second) (flatEq : left.flat = right.flat)
    (failedEq : left.failed = right.failed) : left = right := by
  cases left
  cases right
  cases firstEq
  cases ownerEq
  cases secondEq
  cases flatEq
  cases failedEq
  rfl

omit [DecidableEq Outer] [DecidableEq Middle] in
/-- A coherent cache consistent with its actual tables is reconstructed
exactly from its shadow, including ownership and the failure flag. -/
theorem restore_eq (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (cache : Cache Outer Middle) (coherent : cache.Coherent) (consistent : Consistent alpha beta flat cache) :
    restore alpha beta flat (capture cache) = cache := by
  apply cache_ext
  · funext outer
    cases known : cache.first outer with
    | none => simp only [restore, capture, PostRouting.state, known, Option.isSome_none, Bool.false_eq_true, ite_false]
    | some value =>
      simp only [restore, capture, PostRouting.state, known, Option.isSome_some, ite_true]
      exact congrArg some (consistent.first outer value known)
  · rfl
  · funext middle
    cases known : cache.second middle with
    | none => simp only [restore, capture, known, Option.isSome_none, Bool.false_eq_true, ite_false]
    | some value =>
      simp only [restore, capture, PostRouting.state, known, Option.isSome_some, ite_true]
      cases owner : cache.owner middle with
      | none => exact congrArg some (consistent.second middle value owner known)
      | some outer =>
        have mirrored := (coherent.mirror middle outer owner).trans known
        exact congrArg some (consistent.flat outer value mirrored)
  · funext outer
    cases known : cache.flat outer with
    | none => simp only [restore, capture, known, Option.isSome_none, Bool.false_eq_true, ite_false]
    | some value =>
      simp only [restore, capture, known, Option.isSome_some, ite_true]
      exact congrArg some (consistent.flat outer value known)
  · rfl

variable {count : Nat}

def patched (alpha : Outer → Middle) (selected : Fin count → Outer) (values : Fin count → Middle)
    (source : Outer ⊕ Middle → Middle) : Outer ⊕ Middle → Middle
  | .inl outer => source (.inl outer)
  | .inr middle => match choose (alpha ∘ selected) middle with
    | none => source (.inr middle)
    | some index => values index

/-- The full reconstructed source is exactly the public inner-address patch.
No blanket oracle independence or global alpha injectivity is required. -/
theorem recovered_eq (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (selected : Fin count → Outer) (values : Fin count → Middle) (injective : Function.Injective selected)
    (left right : Cache Outer Middle) (leftCoherent : left.Coherent) (rightCoherent : right.Coherent)
    (leftConsistent : Consistent alpha beta flat left)
    (rightConsistent : Consistent alpha beta (flatPatch selected values flat) right)
    (same : capture left = capture right)
    (firsts : ∀ index, left.first (selected index) = some (alpha (selected index)))
    (seconds : ∀ index, (left.second (alpha (selected index))).isSome = true)
    (fallback : Middle) :
    patched alpha selected values (CompletionExecution.recovered fallback left) =
      CompletionExecution.recovered fallback right := by
  have leftEq := restore_eq alpha beta flat left leftCoherent leftConsistent
  have rightEq := restore_eq alpha beta (flatPatch selected values flat) right rightCoherent rightConsistent
  have rightRestored : restore alpha beta (flatPatch selected values flat) (capture left) = right := by
    rw [same]
    exact rightEq
  funext query
  cases query with
  | inl outer =>
    change (left.first outer).getD fallback = (right.first outer).getD fallback
    rw [← leftEq, ← rightRestored]
    rfl
  | inr middle =>
    change (match choose (alpha ∘ selected) middle with
      | none => (left.second middle).getD fallback | some index => values index) =
      (right.second middle).getD fallback
    cases chosen : choose (alpha ∘ selected) middle with
    | some index =>
      have address := choose_some (alpha ∘ selected) middle index chosen
      change middle = alpha (selected index) at address
      subst middle
      have owner := (leftCoherent.inverse (selected index) (alpha (selected index))).mp (firsts index)
      rw [← rightRestored]
      simp only [restore, capture, PostRouting.state, seconds index, ite_true, owner, Option.getD_some]
      exact (flatPatch_at selected values flat injective index).symm
    | none =>
      have absent := (choose_none (alpha ∘ selected) middle).mp chosen
      cases owner : left.owner middle with
      | none =>
        rw [← leftEq, ← rightRestored]
        simp only [restore, capture, PostRouting.state, owner]
      | some outer =>
        have first := (leftCoherent.inverse outer middle).mpr owner
        have value := leftConsistent.first outer middle first
        have unselected : choose selected outer = none := by
          apply (choose_none selected outer).mpr
          intro index equal
          apply absent index
          change middle = alpha (selected index)
          rw [← equal]
          exact value.symm
        rw [← leftEq, ← rightRestored]
        simp only [restore, capture, PostRouting.state, owner, flatPatch, unselected]

variable [SampleableType Middle]

/-- All final cache facts below follow from the two actual executions.
Readiness is required only at their common original prefix. -/
theorem final_sources {Result : Type} (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (selected : Fin count → Outer) (values : Fin count → Middle) (injective : Function.Injective selected)
    (client : OracleComp (spec Outer Middle) Result) (cache : Cache Outer Middle)
    (valid : Consistent alpha beta flat cache) (invariant : cache.Invariant)
    (firsts : ∀ index, cache.first (selected index) = some (alpha (selected index)))
    (seconds : ∀ index, (cache.second (alpha (selected index))).isSome = true)
    (good : (PrefixCounting.observation alpha beta (flatPatch selected values flat) client
      (restore alpha beta (flatPatch selected values flat) (capture cache))).2.failed = false)
    (fallback : Middle) :
    let left := (simulateQ (answer alpha beta flat)
      (simulateQ (LocalPatchCache.patch alpha selected values) client.withQueryLog)).run cache
    let right := PrefixCounting.observation alpha beta (flatPatch selected values flat) client
      (restore alpha beta (flatPatch selected values flat) (capture cache))
    patched alpha selected values (CompletionExecution.recovered fallback left.2) =
      CompletionExecution.recovered fallback right.2 := by
  let leftClient := simulateQ (LocalPatchCache.patch alpha selected values) client.withQueryLog
  let initial := restore alpha beta (flatPatch selected values flat) (capture cache)
  let left := (simulateQ (answer alpha beta flat) leftClient).run cache
  let right := PrefixCounting.observation alpha beta (flatPatch selected values flat) client initial
  have equal := LocalPatchCache.restored_observations alpha beta flat selected values injective client cache
    valid invariant firsts seconds good
  have shadow : capture left.2 = capture right.2 := congrArg Prod.snd equal
  have leftGood : left.2.failed = false := (congrArg Shadow.failed shadow).trans good
  have leftFacts := FlatAgreement.run_facts flat leftClient cache invariant valid.flat left
    (InnerSelector.run_supported alpha beta flat leftClient cache)
  have initialInvariant := RestoredPostCache.invariant alpha beta (flatPatch selected values flat) cache invariant valid.first
  have initialConsistent := RestoredPostCache.consistent alpha beta (flatPatch selected values flat) (capture cache)
  have rightFacts := FlatAgreement.run_facts (flatPatch selected values flat) client.withQueryLog initial
    initialInvariant initialConsistent.flat right
    (InnerSelector.run_supported alpha beta (flatPatch selected values flat) client.withQueryLog initial)
  have extended := (leftFacts.2.2 leftGood).2
  apply recovered_eq alpha beta flat selected values injective left.2 right.2 (leftFacts.1 leftGood)
    (rightFacts.1 good) (run_consistent alpha beta flat leftClient cache valid)
    (run_consistent alpha beta (flatPatch selected values flat) client.withQueryLog initial initialConsistent)
    shadow _ _ fallback
  · intro index
    exact extended (.inl (selected index)) _ (firsts index)
  · intro index
    cases known : cache.second (alpha (selected index)) with
    | none =>
      have present := seconds index
      simp only [known, Option.isSome_none, Bool.false_eq_true] at present
    | some value =>
      have retained := extended (.inr (alpha (selected index))) value known
      change left.2.second (alpha (selected index)) = some value at retained
      rw [retained]
      rfl

end Generic
open TypedHashChain ByteDoubleHash ByteOracleDomains Generator SigningWordFibers Sighash

/-- Translate the exact split-source relation to the literal raw byte patch
used by the public witness decoder, retaining the original terminal table. -/
theorem byte_patch {bound : Nat} (enough : 32 ≤ bound)
    (alpha : Outside32 bound → Middle) (selected : Fin 9 → Outside32 bound) (words : WordBlock)
    (left right : Cache (Outside32 bound) Middle) (terminal : Input bound → Terminal)
    (same : patched alpha selected (PublicPatchRouting.values words)
      (CompletionExecution.recovered zeroHash left) = CompletionExecution.recovered zeroHash right) :
    PatchedWitnessDecoder.modified enough (PublicPatchRouting.patch alpha selected words)
      (CompletionExecution.byteSource enough left, terminal) =
      (CompletionExecution.byteSource enough right, terminal) := by
  refine Prod.ext ?_ rfl
  funext input
  obtain ⟨query, rfl⟩ := (ByteDoubleHash.queryEquiv bound enough).symm.surjective input
  have equality := congrFun same query
  cases query with
  | inl outer =>
    change (match PublicWitnessPrograms.choose enough (PublicPatchRouting.patch alpha selected words) (.inl outer.val) with
      | none => CompletionExecution.byteSource enough left outer.val
      | some index => CanonicalBlocks.responseEquiv.symm (words index)) =
      CompletionExecution.byteSource enough right outer.val
    rw [PublicPatchRouting.choose_outer]
    simpa only [patched, CompletionExecution.byteSource, Function.comp_apply, ByteDoubleHash.queryEquiv_outside] using equality
  | inr middle =>
    change (match PublicWitnessPrograms.choose enough (PublicPatchRouting.patch alpha selected words) (.inl (encoded enough middle)) with
      | none => CompletionExecution.byteSource enough left (encoded enough middle)
      | some index => CanonicalBlocks.responseEquiv.symm (words index)) =
      CompletionExecution.byteSource enough right (encoded enough middle)
    rw [PublicPatchRouting.choose_inner]
    simp only [patched, PublicPatchRouting.patch, PublicPatchRouting.values,
      CompletionExecution.byteSource, Function.comp_apply, ByteDoubleHash.queryEquiv_encoded] at equality ⊢
    convert equality using 1
    cases choose (alpha ∘ selected) middle <;> rfl

/-- The original public post program itself supplies the old reconstructed
source. The actual restored post supplies the new source; their exact patch
relation is derived from the same good execution and initial selected reads. -/
theorem final_byte_sources {bound : Nat} {Result : Type} (enough : 520 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal) (selected : Fin 9 → Outside32 bound) (words : WordBlock)
    (injective : Function.Injective selected)
    (client : OracleComp (SharedBaseQueries.RawSpec bound) Result) (cache : Cache (Outside32 bound) Middle)
    (valid : Consistent alpha beta flat cache) (invariant : cache.Invariant)
    (firsts : ∀ index, cache.first (selected index) = some (alpha (selected index)))
    (seconds : ∀ index, (cache.second (alpha (selected index))).isSome = true)
    (good : (PrefixCounting.observation alpha beta (flatPatch selected (PublicPatchRouting.values words) flat)
      (SourceExecution.compileTyped enough terminal client)
      (restore alpha beta (flatPatch selected (PublicPatchRouting.values words) flat) (capture cache))).2.failed = false) :
    let left := (simulateQ (answer alpha beta flat)
      (SourceExecution.compileTyped enough terminal
        (PublicWitnessPrograms.execute (by omega) (PublicPatchRouting.patch alpha selected words) client))).run cache
    let right := PrefixCounting.observation alpha beta (flatPatch selected (PublicPatchRouting.values words) flat)
      (SourceExecution.compileTyped enough terminal client)
      (restore alpha beta (flatPatch selected (PublicPatchRouting.values words) flat) (capture cache))
    PatchedWitnessDecoder.modified (by omega) (PublicPatchRouting.patch alpha selected words)
      (CompletionExecution.byteSource (by omega) left.2, terminal) =
      (CompletionExecution.byteSource (by omega) right.2, terminal) := by
  have relation := final_sources alpha beta flat selected (PublicPatchRouting.values words) injective
    (SourceExecution.compileTyped enough terminal client) cache valid invariant firsts seconds good zeroHash
  have forgotten := congrArg Prod.snd (PublicPatchRouting.patched_forget alpha beta flat selected words
    (SourceExecution.compileTyped enough terminal client) cache)
  dsimp only at relation forgotten ⊢
  rw [PublicPatchRouting.execute_compile]
  rw [forgotten]
  exact byte_patch (by omega : 32 ≤ bound) alpha selected words _ _ terminal relation

end PQSBImprove.Security.RecoveredPatchSource

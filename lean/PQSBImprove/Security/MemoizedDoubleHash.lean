/- Public memoization against the actual factored lazy SHA handler. The
failure flag agrees on every path; on good paths the complete original
return, logical byte-query history and physical cache agree. After failure,
owner changes can change repeated answers, so no failed-return equality is
claimed. The public program receives none of alpha, beta or flat. -/
import PQSBImprove.Security.MemoizedState
import PQSBImprove.Security.PublicPatchPreparation

namespace PQSBImprove.Security.MemoizedDoubleHash
open OracleComp OracleSpec LazyDoubleHash DeferredPrivateTables

variable {Outer Middle : Type} [DecidableEq Outer] [DecidableEq Middle]

/-- Deterministic one-step provenance, including the precise good-state
restriction required to preserve previously recorded raw answers. -/
theorem step (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (query : Outer ⊕ Middle) (cache : Cache Outer Middle) (valid : cache.Invariant) :
    let next := (answer alpha beta flat query).run cache
    next.2.Invariant ∧
      (next.2.failed = false → cache.failed = false ∧ FlatAgreement.Extends cache next.2 ∧
        next.2.raw query = some next.1) := by
  cases query with
  | inl outer =>
    cases found : cache.first outer with
    | some value =>
      simp only [answer, StateT.run, found]
      exact ⟨valid, fun good => ⟨good, FlatAgreement.extends_refl _, found⟩⟩
    | none =>
      simp only [answer, StateT.run, found]
      refine ⟨recordFirst_invariant valid outer (alpha outer) found, fun good => ⟨?_, ?_, ?_⟩⟩
      · have parts : cache.failed = false ∧ (cache.owner (alpha outer)).isSome = false ∧
            (cache.second (alpha outer)).isSome = false := by
          simpa only [recordFirst, Bool.or_eq_false_iff, and_assoc] using good
        exact parts.1
      · exact FlatAgreement.extends_first cache outer (alpha outer) found
      · rw [raw_recordFirst, QueryCache.cacheQuery_self]
  | inr middle =>
    cases owner : cache.owner middle with
    | none =>
      cases found : cache.second middle with
      | some value =>
        simp only [answer, StateT.run, owner, found]
        exact ⟨valid, fun good => ⟨good, FlatAgreement.extends_refl _, found⟩⟩
      | none =>
        simp only [answer, StateT.run, owner, found]
        refine ⟨recordSecond_invariant valid middle (beta middle), fun good =>
          ⟨good, FlatAgreement.extends_second cache middle (beta middle) found, ?_⟩⟩
        rw [raw_recordSecond, QueryCache.cacheQuery_self]
    | some outer =>
      cases found : cache.flat outer with
      | some value =>
        simp only [answer, StateT.run, owner, found]
        exact ⟨valid, fun good => ⟨good, FlatAgreement.extends_refl _,
          ((valid good).mirror middle outer owner).symm.trans found⟩⟩
      | none =>
        simp only [answer, StateT.run, owner, found]
        refine ⟨recordSecond_invariant valid middle (flat outer), fun good => ⟨good, ?_, ?_⟩⟩
        · exact FlatAgreement.extends_second cache middle (flat outer)
            (((valid good).mirror middle outer owner).symm.trans found)
        · rw [raw_recordSecond, QueryCache.cacheQuery_self]

theorem absorbing (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (query : Outer ⊕ Middle) (cache : Cache Outer Middle) (failed : cache.failed = true) :
    ((answer alpha beta flat query).run cache).2.failed = true := by
  cases query with
  | inl outer =>
    cases found : cache.first outer <;> simp [answer, StateT.run, found, recordFirst, failed]
  | inr middle =>
    cases owner : cache.owner middle with
    | none => cases found : cache.second middle <;> simp [answer, StateT.run, owner, found, recordSecond, failed]
    | some outer => cases found : cache.flat outer <;> simp [answer, StateT.run, owner, found, recordSecond, failed]

theorem cached (alpha : Outer → Middle) (beta : Middle → Middle) (flat : Outer → Middle)
    (query : Outer ⊕ Middle) (value : Middle) (cache : Cache Outer Middle)
    (valid : cache.Invariant) (good : cache.failed = false) (known : cache.raw query = some value) :
    (answer alpha beta flat query).run cache = (value, cache) := by
  cases query with
  | inl outer =>
    change cache.first outer = some value at known
    simp only [answer, StateT.run, known]
  | inr middle =>
    change cache.second middle = some value at known
    cases owner : cache.owner middle with
    | none => simp only [answer, StateT.run, owner, known]
    | some outer =>
      have mirrored := ((valid good).mirror middle outer owner).trans known
      simp only [answer, StateT.run, owner, mirrored]

section Byte
open ByteDoubleHash TypedHashChain
variable {bound : Nat}

def handler (enough : 32 ≤ bound) (alpha : Outside32 bound → TypedHashChain.Middle)
    (beta : TypedHashChain.Middle → TypedHashChain.Middle) (flat : Outside32 bound → TypedHashChain.Middle) :
    QueryImpl (byteSpec bound) (StateT (Cache (Outside32 bound) TypedHashChain.Middle) Id) :=
  ⟨fun input => answer alpha beta flat (queryEquiv bound enough input)⟩

def system (enough : 32 ≤ bound) (alpha : Outside32 bound → TypedHashChain.Middle)
    (beta : TypedHashChain.Middle → TypedHashChain.Middle) (flat : Outside32 bound → TypedHashChain.Middle) :
    MemoizedState.System (Input bound) TypedHashChain.Middle (Cache (Outside32 bound) TypedHashChain.Middle) where
  handler := handler enough alpha beta flat
  valid := Cache.Invariant
  failed := Cache.failed
  recorded cache input := cache.raw (queryEquiv bound enough input)
  preserves input cache valid := (step alpha beta flat (queryEquiv bound enough input) cache valid).1
  absorbing input cache failed := absorbing alpha beta flat (queryEquiv bound enough input) cache failed
  cached input value cache valid good known := cached alpha beta flat (queryEquiv bound enough input) value cache valid good known
  old input cache valid good other value known :=
    ((step alpha beta flat (queryEquiv bound enough input) cache valid).2 good).2.1
      (queryEquiv bound enough other) value known
  fresh input cache valid good := ((step alpha beta flat (queryEquiv bound enough input) cache valid).2 good).2.2

/-- This is the actual byte/split query compiler, not a replacement oracle. -/
theorem handler_compile {Result : Type} (enough : 32 ≤ bound) (alpha : Outside32 bound → TypedHashChain.Middle)
    (beta : TypedHashChain.Middle → TypedHashChain.Middle) (flat : Outside32 bound → TypedHashChain.Middle)
    (client : OracleComp (byteSpec bound) Result) :
    simulateQ (handler enough alpha beta flat) client =
      simulateQ (answer alpha beta flat) (ByteDoubleHash.compile bound enough client) := by
  induction client using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind input next ih =>
    simp only [ByteDoubleHash.compile, simulateQ_bind, simulateQ_spec_query,
      ByteDoubleHash.route, handler, simulateQ_spec_query]
    exact congrArg (_ >>= ·) (funext ih)

/-- The public memoized byte program preserves failure and, on good runs,
all original output/log data and every physical cache field. Initial state
may contain earlier setup/adversary receipts; no hidden state enters the
public program itself. -/
theorem public_match {Result : Type} (enough : 32 ≤ bound) (alpha : Outside32 bound → TypedHashChain.Middle)
    (beta : TypedHashChain.Middle → TypedHashChain.Middle) (flat : Outside32 bound → TypedHashChain.Middle)
    (client : OracleComp (byteSpec bound) Result) (cache : Cache (Outside32 bound) TypedHashChain.Middle)
    (valid : cache.Invariant) :
    let original := (simulateQ (answer alpha beta flat) (ByteDoubleHash.compile bound enough client.withQueryLog)).run cache
    let memoized := (simulateQ (answer alpha beta flat)
      (ByteDoubleHash.compile bound enough (MemoizedQueries.publicProgram client))).run cache
    original.2.failed = memoized.2.failed ∧
      (original.2.failed = false → original = (memoized.1.1, memoized.2)) := by
  have matched := MemoizedState.public_match (system enough alpha beta flat) client cache valid
  change let original := (simulateQ (handler enough alpha beta flat) client.withQueryLog).run cache
         let memoized := (simulateQ (handler enough alpha beta flat) (MemoizedQueries.publicProgram client)).run cache
         original.2.failed = memoized.2.failed ∧
           (original.2.failed = false → original = (memoized.1.1, memoized.2)) at matched
  simpa only [handler_compile] using matched

end Byte
end PQSBImprove.Security.MemoizedDoubleHash

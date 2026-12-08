/- Execute the literal base game's honest component service through actual
shared-byte oracle programs. Secret roots belong only to the game service;
public adversary and offered-tree constructors never receive them. Request
aborts, every actual reply and the complete transcript agree with the
pinned interpreter. A depth-one reply performs the same shared SHA query
as the hash-chain scheme, while depth zero returns its selected root.

Service queries are not adversary queries in the base game's budget. The
proof-only physical interpreter is used for same-oracle law comparisons;
this module assigns it no unproved total execution budget. -/
import PQSBImprove.Security.PublicPatchPreparation

noncomputable section
namespace PQSBImprove.Security.HonestRequestProgram
open OracleComp OracleSpec Introspection.Malleable
open TypedHashChain ByteOracleDomains WitnessBaseReduction
open scoped ENNReal

section Generic
variable {X V K P N S A : Type} {count : Nat}
variable (allowed : (Fin count → Option N) → Fin count → N → Bool)
    (service : Fin count → N → OracleComp (X →ₒ V) S)

/-- The private service executes only at a valid, previously unanswered
request. All ordinary queries remain the original public queries. -/
def requests : Introspection.Script.SimTree X V N S count A → Requests N S count →
    OracleComp (X →ₒ V) (Option (A × Requests N S count))
  | .done output, prior => pure (some (output, prior))
  | .query input next, prior => do
      let reply ← (X →ₒ V).query input
      requests (next reply) prior
  | .request position entry next, prior =>
      if (prior position).isNone && allowed prior.asked position entry then do
        let reply ← service position entry
        requests (next reply) (Function.update prior position (some (entry, reply)))
      else pure none

/-- The same service for a final literal malleable-signature tree. -/
def base : Tree X V N S count → Requests N S count →
    OracleComp (X →ₒ V) (Option ((Fin count → N) × (Fin count → S) × Requests N S count))
  | .done selections values, prior => pure (some (selections, values, prior))
  | .query input next, prior => do
      let reply ← (X →ₒ V).query input
      base (next reply) prior
  | .request position entry next, prior =>
      if (prior position).isNone && allowed prior.asked position entry then do
        let reply ← service position entry
        base (next reply) (Function.update prior position (some (entry, reply)))
      else pure none

theorem requests_eval (scheme : Scheme X V K P N S count) (oracle : X → V) (key : K)
    (sameAllowed : allowed = scheme.allowed)
    (sameReply : ∀ position entry, evalWithAnswerFn (QueryImpl.ofFn oracle) (service position entry) =
      scheme.sign oracle key position entry)
    (tree : Introspection.Script.SimTree X V N S count A) (prior : Requests N S count) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (requests allowed service tree prior) = tree.run scheme oracle key prior := by
  subst allowed
  induction tree generalizing prior with
  | done output => rfl
  | query input next ih =>
    simp only [requests, evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query, QueryImpl.ofFn_apply,
      Introspection.Script.SimTree.run]
    exact ih _ _
  | request position entry next ih =>
    simp only [requests, Introspection.Script.SimTree.run]
    split
    · simp only [evalWithAnswerFn_bind, sameReply]
      exact ih _ _
    · rfl

theorem base_eval (scheme : Scheme X V K P N S count) (oracle : X → V) (key : K)
    (sameAllowed : allowed = scheme.allowed)
    (sameReply : ∀ position entry, evalWithAnswerFn (QueryImpl.ofFn oracle) (service position entry) =
      scheme.sign oracle key position entry)
    (tree : Tree X V N S count) (prior : Requests N S count) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (base allowed service tree prior) = run scheme oracle key tree prior := by
  subst allowed
  induction tree generalizing prior with
  | done selections values => rfl
  | query input next ih =>
    simp only [base, evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query, QueryImpl.ofFn_apply, run]
    exact ih _ _
  | request position entry next ih =>
    simp only [base, run]
    split
    · simp only [evalWithAnswerFn_bind, sameReply]
      exact ih _ _
    · rfl

/-- Interpreting public oracle code before its continuation is an exact
program equality, not just equality after fixing an oracle. -/
theorem base_append (program : OracleComp (X →ₒ V) A) (next : A → Tree X V N S count)
    (prior : Requests N S count) :
    base allowed service (SharedChallengeReduction.append program next) prior =
      program >>= fun output => base allowed service (next output) prior := by
  induction program using OracleComp.inductionOn with
  | pure output => rfl
  | query_bind input continuation ih =>
    simp only [SharedChallengeReduction.append_query, base, bind_assoc]
    congr 1
    funext value
    exact ih value

/-- Request interpretation and public continuation preserve the literal
abort behavior and updated transcript in the same physical execution. -/
theorem base_toBase (tree : Introspection.Script.SimTree X V N S count A)
    (next : A → Tree X V N S count) (prior : Requests N S count) :
    base allowed service (tree.toBase next) prior =
      requests allowed service tree prior >>= fun result => match result with
        | none => pure none
        | some (output, updated) => base allowed service (next output) updated := by
  induction tree generalizing prior with
  | done output => rfl
  | query input child ih =>
    simp only [Introspection.Script.SimTree.toBase, base, requests, bind_assoc]
    congr 1
    funext value
    exact ih value prior
  | request position entry child ih =>
    simp only [Introspection.Script.SimTree.toBase, base, requests]
    split
    · simp only [bind_assoc]
      congr 1
      funext value
      exact ih value _
    · rfl

end Generic

variable {bound : Nat} {A : Type}

/-- The only private input is the selected root vector held by the honest
signing service. The public tree does not receive this vector. -/
def service (enough : 520 ≤ bound) (roots : Fin 113 → Item) (_position : Fin 11) (entry : Selections) :
    OracleComp (SharedBaseQueries.RawSpec bound) Values :=
  if entry.2 = 0 then pure (.inl (roots entry.1)) else
    Sum.inr <$> liftM ((SharedBaseQueries.RawSpec bound).query (.inl (widen enough (roots entry.1))))

theorem service_eval (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (oracle : FullInput bound → Item) (key : ByteChainSecurity.Key) (position : Fin 11) (entry : Selections) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (service enough key.1 position entry) =
      (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).sign oracle key position entry := by
  rw [FullSourceSimulation.full_sign]
  rcases entry with ⟨index, depth⟩
  fin_cases depth <;> rfl

/-- A depth-zero service call has no hash query; depth one has one. -/
theorem service_bound (enough : 520 ≤ bound) (roots : Fin 113 → Item) (position : Fin 11) (entry : Selections) :
    IsTotalQueryBound (service enough roots position entry) 1 := by
  unfold service
  split <;> simp [IsTotalQueryBound]

def offered (enough : 520 ≤ bound) (key : ByteChainSecurity.Key)
    (tree : RequestTree bound A) (prior : Transcript) :
    OracleComp (SharedBaseQueries.RawSpec bound) (Option (A × Transcript)) :=
  requests ChainAdapter.allowed (service enough key.1) tree prior

def adversary (enough : 520 ≤ bound) (key : ByteChainSecurity.Key)
    (tree : BaseTree bound) (prior : Transcript) :
    OracleComp (SharedBaseQueries.RawSpec bound) (Option ((Fin 11 → Selections) × (Fin 11 → Values) × Transcript)) :=
  base ChainAdapter.allowed (service enough key.1) tree prior

theorem offered_eval (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (oracle : FullInput bound → Item) (key : ByteChainSecurity.Key) (tree : RequestTree bound A) (prior : Transcript) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (offered enough key tree prior) =
      tree.run (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) oracle key prior :=
  requests_eval _ _ _ _ _ rfl (service_eval enough secrets oracle key) tree prior

theorem adversary_eval (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (oracle : FullInput bound → Item) (key : ByteChainSecurity.Key) (tree : BaseTree bound) (prior : Transcript) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (adversary enough key tree prior) =
      run (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) oracle key tree prior :=
  base_eval _ _ _ _ _ rfl (service_eval enough secrets oracle key) tree prior

/-- A literal honest-service execution in the independent three-table
model is bounded by its original raw-table event on the good branch.
The key is fixed here; generated keygen and public sampling must be retained
inside the surrounding experiment when this lemma is averaged. -/
theorem reverse_event (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (terminal : ByteDoubleHash.Input bound → Terminal) (key : ByteChainSecurity.Key)
    (tree : BaseTree bound) (prior : Transcript)
    (event : Option ((Fin 11 → Selections) × (Fin 11 → Values) × Transcript) → Prop) :
    Pr{let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
        (OracleScript.compile terminal (adversary enough key tree prior))}[
      event result.1.1 ∧ result.2.failed = false] ≤
      Pr{let source ← $ᵗ (ByteDoubleHash.Input bound → Middle)}[
        event (run (fullScheme bound enough (PatchedWitnessDecoder.base secrets))
          (liftFull (source, terminal)) key tree prior)] := by
  have comparison := DummyPrefix.independent_good_le_raw (by omega : 32 ≤ bound)
    (OracleScript.compile terminal (adversary enough key tree prior)) (fun result => event result.1)
  simpa only [PrivateQueryBound.observe, OracleScript.compile_eval, adversary_eval enough secrets] using comparison

end PQSBImprove.Security.HonestRequestProgram

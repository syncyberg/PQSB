/- The public offered witness tree with a proof-only discarded source
prefix. The supplied offered position determines the visited prefix; no
candidate success test or hidden rejected word chooses it. Every static
full oracle gives exactly the bounded public tree's return and complete
request transcript, hence the same literal base win. The dummy's physical
query log is deliberately not equated with the erased tree's log.

This erasure does not identify a restored lazy cache with the public raw
patch. That good-branch state relation is a separate obligation. -/
import PQSBImprove.Security.DummyPrefix
import PQSBImprove.Security.PublicOfferedWitness

noncomputable section
namespace PQSBImprove.Security.DummyOfferedWitness
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields
open TypedHashChain ByteOracleDomains Generator SigningWordFibers FullChallengeProgram
open Introspection.Malleable WitnessBaseReduction PublicOfferedWitness
open scoped ENNReal

variable {bound count : Nat} {Before K P : Type}

/-- Retain every scheduled attempt through the independently offered one. -/
def noncePrefix (schedule : Fin count → SourceByteBounds.Nonce) (index : Fin count) :
    List SourceByteBounds.Nonce := (List.ofFn schedule).take (index.val + 1)

/-- This is a literal public tree. Its extra scan's answers are discarded;
the already returned offer and actual request transcript remain intact. -/
def tree (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (contexts : Before → Context)
    (components : ∀ before, ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before) (schedule : Fin count → SourceByteBounds.Nonce)
    (post : Prior bound Before → Release count → WitnessBaseReduction.Program bound) (choice : Choice bound count) : BaseTree bound :=
  SharedChallengeReduction.append (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog fun before =>
    match choice with
    | none => finish (idle (post before none))
    | some (index, offered) => offered.toBase fun result =>
      SharedChallengeReduction.append
        (DummyPrefix.source enough pool first pub fits (contexts before.1.1) before.1.2 (noncePrefix schedule index)) fun _ =>
      finish (released enough pool first pub fits (contexts before.1.1) before.1.2
        (schedule index) result.2 (post before (some (index, result.1, result.2))))

/-- Exact arbitrary-prior execution equality includes honest signing replies,
request aborts and the actual overlap-aware emitted output. -/
theorem tree_run (base : Scheme (FullInput bound) Item K P Selections Values 11)
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (contexts : Before → Context)
    (components : ∀ before, ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before) (schedule : Fin count → SourceByteBounds.Nonce)
    (post : Prior bound Before → Release count → WitnessBaseReduction.Program bound) (choice : Choice bound count)
    (oracle : FullInput bound → Item) (key : K) (prior : Transcript) :
    run base oracle key (tree enough pool first pub fits contexts components pre schedule post choice) prior =
      run base oracle key (PublicOfferedWitness.tree enough pool first pub fits contexts components pre schedule post choice) prior := by
  rw [tree, PublicOfferedWitness.tree, SharedChallengeReduction.run_append, SharedChallengeReduction.run_append]
  cases choice with
  | none => rfl
  | some choice =>
    rcases choice with ⟨index, offered⟩
    rw [Introspection.Script.SimTree.run_toBase, Introspection.Script.SimTree.run_toBase]
    simp only [SharedChallengeReduction.run_append]

/-- The base winning event sees the exact same final tuple and transcript. -/
theorem tree_winsFrom (base : Scheme (FullInput bound) Item K P Selections Values 11)
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (contexts : Before → Context)
    (components : ∀ before, ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before) (schedule : Fin count → SourceByteBounds.Nonce)
    (post : Prior bound Before → Release count → WitnessBaseReduction.Program bound) (choice : Choice bound count)
    (oracle : FullInput bound → Item) (key : K) (prior : Transcript) :
    WinsFrom base oracle key (tree enough pool first pub fits contexts components pre schedule post choice) prior ↔
      WinsFrom base oracle key (PublicOfferedWitness.tree enough pool first pub fits contexts components pre schedule post choice) prior := by
  simp only [WinsFrom, tree_run]

theorem tree_wins (base : Scheme (FullInput bound) Item K P Selections Values 11)
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (contexts : Before → Context)
    (components : ∀ before, ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before) (schedule : Fin count → SourceByteBounds.Nonce)
    (post : Prior bound Before → Release count → WitnessBaseReduction.Program bound) (choice : Choice bound count)
    (oracle : FullInput bound → Item) (key : K) :
    wins base oracle key (tree enough pool first pub fits contexts components pre schedule post choice) ↔
      wins base oracle key (PublicOfferedWitness.tree enough pool first pub fits contexts components pre schedule post choice) :=
  tree_winsFrom base enough pool first pub fits contexts components pre schedule post choice oracle key Requests.empty

/-- Clients and offers are sampled from the public key before prequeries,
exactly as in the already bounded public adversary. -/
def randomized (enough : 520 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes)
    (fits : ∀ publicKey, blockBound (publicPool publicKey) (55 + level.val) pub ≤ bound)
    (schedule : Fin count → SourceByteBounds.Nonce)
    (clients : (Fin 113 → Item) → ProbComp (Client bound count Before)) : ByteChainSecurity.FullAdversary bound 11 :=
  fun publicKey => do
    let client ← clients publicKey
    tree enough (publicPool publicKey) (55 + level.val) pub (fits publicKey)
      client.contexts client.components client.pre schedule client.post <$>
      FullSourceSimulation.offered enough level (List.ofFn (id : Fin count → Fin count)) publicKey

/-- The proof-only sampler is erased pointwise at each actual oracle and
key. This statement does not assign it the erased adversary's query bound. -/
theorem randomized_event (base : Scheme (FullInput bound) Item K (Fin 113 → Item) Selections Values 11)
    (enough : 520 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes)
    (fits : ∀ publicKey, blockBound (publicPool publicKey) (55 + level.val) pub ≤ bound)
    (schedule : Fin count → SourceByteBounds.Nonce)
    (clients : (Fin 113 → Item) → ProbComp (Client bound count Before))
    (oracle : FullInput bound → Item) (key : K) :
    Pr{let selected ← randomized enough level pub fits schedule clients (base.pk key)}[wins base oracle key selected] =
      Pr{let selected ← PublicOfferedWitness.randomized enough level pub fits schedule clients (base.pk key)}[
        wins base oracle key selected] := by
  simp only [randomized, PublicOfferedWitness.randomized, PublicOfferedWitness.adversary,
    map_bind]
  apply Introspection.Script.prEvent_bind_congr' (clients (base.pk key))
  intro client
  simp only [Functor.map_map]
  exact prEvent_congr _ _ _ fun choice => tree_wins base enough _ _ _ _ _ _ _ _ _ _ oracle key

/-- Only the erased public tree is charged. The original full-byte hash
and generated-key experiment is retained, with no scan-length loss. -/
theorem randomized_advantage_le (enough : 520 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes)
    (fits : ∀ publicKey, blockBound (publicPool publicKey) (55 + level.val) pub ≤ bound)
    (schedule : Fin count → SourceByteBounds.Nonce)
    (clients : (Fin 113 → Item) → ProbComp (Client bound count Before))
    (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell)) (preQueries postQueries : Nat)
    (preBound : ∀ publicKey client, client ∈ support (clients publicKey) → IsTotalQueryBound client.pre preQueries)
    (postBound : ∀ publicKey client, client ∈ support (clients publicKey) →
      ∀ before release, IsTotalQueryBound (client.post before release) postQueries) :
    Pr{let tables ← @uniformSample (FullTables bound) (fullSampler bound);
       let key ← (fullScheme bound enough (PatchedWitnessDecoder.base (KeySampling.idealSecrets permutations))).keygen (liftFull tables);
       let selected ← randomized enough level pub fits schedule clients key.2}[
      wins (fullScheme bound enough (PatchedWitnessDecoder.base (KeySampling.idealSecrets permutations)))
        (liftFull tables) key selected] ≤ ByteChainSecurity.securityBound (preQueries + postQueries + 34) := by
  have erased := PublicOfferedWitness.randomized_advantage_le enough level pub fits schedule clients
    permutations preQueries postQueries preBound postBound
  refine le_trans ?_ erased
  apply le_of_eq
  apply Introspection.Script.prEvent_bind_congr' (@uniformSample (FullTables bound) (fullSampler bound))
  intro tables
  apply Introspection.Script.prEvent_bind_congr' ((fullScheme bound enough (PatchedWitnessDecoder.base
    (KeySampling.idealSecrets permutations))).keygen (liftFull tables))
  intro key
  exact randomized_event _ enough level pub fits schedule clients (liftFull tables) key

end PQSBImprove.Security.DummyOfferedWitness

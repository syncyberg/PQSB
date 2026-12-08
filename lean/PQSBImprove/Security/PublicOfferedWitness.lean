/- Public original-byte source-offer adversaries. Prequeries and the four
component prereads run before the actual offered request tree. A successful
public offer prepares its eleven-query raw patch, runs the original post
client through it, then emits the overlap-aware nineteen-query base output.
The idle branch executes the original post client and ordinary decoder.

The initial sampler depends only on the public key. No private routing
state, rejected word, complete oracle, or honest-root vector constructs this
tree. Identifying this public raw patch with a factorized restored execution
is a separate obligation; the exact execution laws here make no such claim. -/
import PQSBImprove.Security.PatchedWitnessDecoder
import PQSBImprove.Security.SourceSigningPrephase

noncomputable section
namespace PQSBImprove.Security.PublicOfferedWitness
set_option maxHeartbeats 800000
open OracleComp OracleSpec Selection Segwit Sighash CanonicalFields
open TypedHashChain ByteOracleDomains Generator SigningWordFibers FullChallengeProgram
open Introspection.Malleable WitnessBaseReduction

variable {bound count : Nat} {Before : Type}

abbrev Prior (bound : Nat) (Before : Type) :=
  (Before × (Middle × Middle)) × QueryLog (SharedBaseQueries.RawSpec bound)
abbrev Release (count : Nat) := Option (Fin count × GeneralPayload.Payload × WordBlock)
abbrev Choice (bound count : Nat) := Option (Fin count × RequestTree bound (GeneralPayload.Payload × WordBlock))
abbrev PairProgram (bound : Nat) := OracleComp (SharedBaseQueries.RawSpec bound) PatchedWitnessDecoder.Pair

def finish (program : PairProgram bound) : BaseTree bound :=
  SharedChallengeReduction.append program (fun pair => .done pair.1 pair.2)

theorem finish_run {K P : Type} (base : Scheme (FullInput bound) Item K P Selections Values 11)
    (oracle : FullInput bound → Item) (key : K) (program : PairProgram bound) (prior : Transcript) :
    run base oracle key (finish program) prior =
      let pair := evalWithAnswerFn (QueryImpl.ofFn oracle) program
      some (pair.1, pair.2, prior) := by
  rw [finish, SharedChallengeReduction.run_append]
  rfl

theorem finish_bound (program : PairProgram bound) (queries : Nat)
    (bounded : IsTotalQueryBound program queries) : (finish program).Within queries :=
  SharedChallengeReduction.append_within _ _ queries 0 bounded (fun _ => .done _ _ _)

def idle (client : WitnessBaseReduction.Program bound) : PairProgram bound := do
  let output ← client
  let payload ← WitnessPayloadDecoder.program output.pool output.witness
  pure (payload.selections, payload.values)

theorem idle_eval (enough : 520 ≤ bound) (tables : FullTables bound)
    (client : WitnessBaseReduction.Program bound) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (idle client) =
      let output := evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) client
      let payload := WitnessPayloadDecoder.decode (OraclePrimitives.algorithms tables) output.pool output.witness
      (payload.selections, payload.values) := by
  simp only [idle, evalWithAnswerFn_bind, WitnessPayloadDecoder.program_eval enough, evalWithAnswerFn_pure]

theorem idle_bound (client : WitnessBaseReduction.Program bound) (queries : Nat)
    (bounded : IsTotalQueryBound client queries) : IsTotalQueryBound (idle client) (queries + 19) := by
  apply isTotalQueryBound_bind bounded
  intro output
  exact isTotalQueryBound_bind (WitnessPayloadDecoder.program_bound output.pool output.witness) (n₂ := 0) (fun _ => by trivial)

def released (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context) (values : Middle × Middle)
    (nonce : SourceByteBounds.Nonce) (words : WordBlock) (client : WitnessBaseReduction.Program bound) : PairProgram bound := do
  let patch ← PublicWitnessPrograms.prepare enough pool first pub fits context values nonce words
  let output ← PublicWitnessPrograms.execute (by omega) patch client
  PatchedWitnessDecoder.program enough patch output

theorem released_eval (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context) (values : Middle × Middle)
    (nonce : SourceByteBounds.Nonce) (words : WordBlock) (client : WitnessBaseReduction.Program bound)
    (tables : FullTables bound) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (released enough pool first pub fits context values nonce words client) =
      let patch := PublicWitnessPrograms.prepared enough pool first pub fits context values nonce words (liftFull tables)
      let output := evalWithAnswerFn (QueryImpl.ofFn (liftFull (PatchedWitnessDecoder.modified (by omega) patch tables))) client
      PatchedWitnessDecoder.decode enough patch tables output := by
  simp only [released, evalWithAnswerFn_bind, PublicWitnessPrograms.prepare_eval,
    PublicWitnessPrograms.execute_eval, ← PatchedWitnessDecoder.lift_modified,
    PatchedWitnessDecoder.program_eval]

theorem released_bound (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (context : Context) (values : Middle × Middle)
    (nonce : SourceByteBounds.Nonce) (words : WordBlock) (client : WitnessBaseReduction.Program bound)
    (queries : Nat) (bounded : IsTotalQueryBound client queries) :
    IsTotalQueryBound (released enough pool first pub fits context values nonce words client) (11 + (queries + 19)) := by
  apply isTotalQueryBound_bind (PublicWitnessPrograms.prepare_bound enough pool first pub fits context values nonce words)
  intro patch
  exact isTotalQueryBound_bind (PublicWitnessPrograms.execute_bound (by omega) patch client queries bounded)
    (PatchedWitnessDecoder.program_bound enough patch)

/-- The source-shaped program retains the actual enriched prequery log,
selected index, ordered payload, full word block, and honest request replies. -/
def tree (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (contexts : Before → Context)
    (components : ∀ before, ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before) (schedule : Fin count → SourceByteBounds.Nonce)
    (post : Prior bound Before → Release count → WitnessBaseReduction.Program bound) (choice : Choice bound count) : BaseTree bound :=
  SharedChallengeReduction.append (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog fun before =>
    match choice with
    | none => finish (idle (post before none))
    | some (index, offered) => offered.toBase fun result =>
      finish (released enough pool first pub fits (contexts before.1.1) before.1.2
        (schedule index) result.2 (post before (some (index, result.1, result.2))))

/-- Exact execution, not just a relation between chosen proof payloads. -/
theorem tree_run {K P : Type} (base : Scheme (FullInput bound) Item K P Selections Values 11)
    (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (contexts : Before → Context)
    (components : ∀ before, ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before) (schedule : Fin count → SourceByteBounds.Nonce)
    (post : Prior bound Before → Release count → WitnessBaseReduction.Program bound) (choice : Choice bound count)
    (tables : FullTables bound) (key : K) (prior : Transcript) :
    run base (liftFull tables) key (tree enough pool first pub fits contexts components pre schedule post choice) prior =
      let before := evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
        (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog
      match choice with
      | none =>
        let pair := evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (idle (post before none))
        some (pair.1, pair.2, prior)
      | some (index, offered) => (offered.run base (liftFull tables) key prior).map fun result =>
        let pair := evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
          (released enough pool first pub fits (contexts before.1.1) before.1.2 (schedule index)
            result.1.2 (post before (some (index, result.1.1, result.1.2))))
        (pair.1, pair.2, result.2) := by
  rw [tree, SharedChallengeReduction.run_append]
  cases choice with
  | none => exact finish_run _ _ _ _ _
  | some choice =>
    rcases choice with ⟨index, offered⟩
    rw [Introspection.Script.SimTree.run_toBase]
    simp only [finish_run]
    cases offered.run base (liftFull tables) key prior <;> rfl

theorem tree_bound (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (contexts : Before → Context)
    (components : ∀ before, ComponentFits bound (contexts before))
    (pre : OracleComp (SharedBaseQueries.RawSpec bound) Before) (schedule : Fin count → SourceByteBounds.Nonce)
    (post : Prior bound Before → Release count → WitnessBaseReduction.Program bound) (choice : Choice bound count)
    (preQueries postQueries : Nat) (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ before release, IsTotalQueryBound (post before release) postQueries)
    (offeredBound : ∀ index offered, choice = some (index, offered) → offered.Within 0) :
    (tree enough pool first pub fits contexts components pre schedule post choice).Within (preQueries + postQueries + 34) := by
  have preBudget := SourceSigningPrephase.enrich_bound enough contexts components pre preQueries preBound
  have logged : IsTotalQueryBound (SourceSigningPrephase.enrich enough contexts components pre).withQueryLog (preQueries + 4) :=
    (isTotalQueryBound_withQueryLog_iff _ _).mpr preBudget
  have final : (tree enough pool first pub fits contexts components pre schedule post choice).Within
      ((preQueries + 4) + (11 + (postQueries + 19))) := by
    apply SharedChallengeReduction.append_within _ _ _ _ logged
    intro before
    cases choice with
    | none =>
      have smaller := finish_bound _ _ (idle_bound _ postQueries (postBound before none))
      simpa only [Nat.add_comm] using Introspection.Script.tree_within_add _ _ smaller 11
    | some value =>
      rcases value with ⟨index, offered⟩
      have leaves (result : GeneralPayload.Payload × WordBlock) :
          (finish (released enough pool first pub fits (contexts before.1.1) before.1.2
            (schedule index) result.2 (post before (some (index, result.1, result.2))))).Within
              (11 + (postQueries + 19)) :=
        finish_bound (released enough pool first pub fits (contexts before.1.1) before.1.2
          (schedule index) result.2 (post before (some (index, result.1, result.2)))) _
          (released_bound enough pool first pub fits (contexts before.1.1) before.1.2
            (schedule index) result.2 (post before (some (index, result.1, result.2))) postQueries
            (postBound before (some (index, result.1, result.2))))
      simpa only [Nat.zero_add] using Introspection.Script.SimTree.toBase_within _ _ leaves offered 0
        (offeredBound index offered rfl)
  convert final using 1; omega

/-- Changing final admissibility has no effect on actual request execution. -/
theorem offered_run_same (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (level : SourceSimulation.Level) (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool)
    (oracle : FullInput bound → Item) (key : ByteChainSecurity.Key)
    (offered : RequestTree bound A) (prior : Transcript) :
    offered.run (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) oracle key prior =
      offered.run (FullSourceSimulation.construction enough secrets level checker).base oracle key prior := by
  have allowedSame : (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).allowed =
      (FullSourceSimulation.construction enough secrets level checker).base.allowed := rfl
  have signSame : (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).sign =
      (FullSourceSimulation.construction enough secrets level checker).base.sign := rfl
  induction offered generalizing prior with
  | done value => rfl
  | query input next ih => exact ih (oracle input) prior
  | request position entry next ih =>
    simp only [Introspection.Script.SimTree.run, allowedSame, signSame]
    split
    · exact ih _ _
    · rfl

/-- The actual source sampler keeps its exact complete honest transcript
under permissive final verification as well. -/
theorem offered_requests (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (level : SourceSimulation.Level) (oracle : FullInput bound → Item) (key : ByteChainSecurity.Key)
    (schedule : List (Fin count)) (index : Fin count)
    (offered : RequestTree bound (GeneralPayload.Payload × WordBlock))
    (present : some (index, offered) ∈ support (FullSourceSimulation.offered enough level schedule key.2)) :
    ∃ payload word, offered.run (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) oracle key Requests.empty =
      some ((payload, word), (FullSourceSimulation.construction enough secrets level (fun _ _ _ => true)).full payload) := by
  rw [offered_run_same enough secrets level (fun _ _ _ => true)]
  exact FullSourceSimulation.offered_requests enough secrets level (fun _ _ _ => true) oracle key schedule index offered present

theorem finish_wins {K P : Type} (base : Scheme (FullInput bound) Item K P Selections Values 11)
    (oracle : FullInput bound → Item) (key : K) (program : PairProgram bound) (prior : Transcript) :
    WinsFrom base oracle key (finish program) prior ↔
      let pair := evalWithAnswerFn (QueryImpl.ofFn oracle) program
      base.verify oracle (base.pk key) pair.1 pair.2 = true ∧ pair ∉ base.mall oracle (base.pk key) prior := by
  simp [WinsFrom, finish_run, and_assoc]

theorem full_verify (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (tables : FullTables bound) :
    (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).verify (liftFull tables) =
      (PatchedWitnessDecoder.base secrets).verify (liftTable (PatchedWitnessDecoder.typed tables)) := by
  change (PatchedWitnessDecoder.base secrets).verify (fun input =>
    liftFull tables ((queryEquiv bound enough).symm (.inl input))) = _
  rw [FullSourceSimulation.restricted, WitnessBaseReduction.restricted_algorithms]
  rfl

theorem full_mall (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (tables : FullTables bound) :
    (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).mall (liftFull tables) =
      (PatchedWitnessDecoder.base secrets).mall (liftTable (PatchedWitnessDecoder.typed tables)) := by
  change (PatchedWitnessDecoder.base secrets).mall (fun input =>
    liftFull tables ((queryEquiv bound enough).symm (.inl input))) = _
  rw [FullSourceSimulation.restricted, WitnessBaseReduction.restricted_algorithms]
  rfl

/-- Actual public preparation and post execution determine the proof
output. A trace witness is evidence only, never an adversary input. -/
theorem released_wins_or_equalTag (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool)
    (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (context : Context) (values : Middle × Middle) (nonce : SourceByteBounds.Nonce) (words : WordBlock)
    (client : WitnessBaseReduction.Program bound) (tables : FullTables bound)
    (patch : PublicWitnessPrograms.Patch)
    (prepared : PublicWitnessPrograms.prepared enough pool first pub fits context values nonce words (liftFull tables) = patch)
    (output : WitnessBaseReduction.Output)
    (produced : evalWithAnswerFn (QueryImpl.ofFn (liftFull (PatchedWitnessDecoder.modified (by omega) patch tables))) client = output)
    (secrets : ProbComp (Fin 113 → Item)) (key : ByteChainSecurity.Key)
    (publicKey : key.2 = fun index => embedTerminal (output.pool index))
    (unique : Function.Injective output.pool) (forgedContext : Context) (forgedFirst : Nat) (forgedPub : Bytes)
    (bounded : WitnessPayloadDecoder.Bounded output.witness) (trace : Transaction.WitnessTrace)
    (valid : trace.Valid ((OraclePrimitives.algorithms (PatchedWitnessDecoder.modified (by omega) patch tables)).environment forgedContext)
      output.pool forgedFirst forgedPub output.witness)
    (outside : ∀ index, (bytes (key.1 index)).length ≠ 32) (prior : Transcript)
    (honest : DerivableIndices.HonestRequests (liftTable (PatchedWitnessDecoder.typed tables)) key.1 prior)
    (notDerived : ∃ payload : Transaction.OracleDisclosure.Payload, payload.Matches trace output.witness ∧
      ¬ payload.Derivable (OraclePrimitives.algorithms (PatchedWitnessDecoder.modified (by omega) patch tables)) prior) :
    WinsFrom (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull tables) key
      (finish (released enough pool first pub fits context values nonce words client)) prior ∨
        PatchedWitnessDecoder.EqualTag enough patch tables output key.1 := by
  rcases PatchedWitnessDecoder.accepted_or_equalTag enough patch tables output unique forgedContext forgedFirst
    forgedPub bounded trace valid secrets key.1 outside prior honest notDerived with winning | exception
  · left
    rw [finish_wins, released_eval, prepared]
    dsimp only
    rw [produced, full_verify, full_mall]
    change (PatchedWitnessDecoder.base secrets).verify (liftTable (PatchedWitnessDecoder.typed tables)) key.2
        (PatchedWitnessDecoder.decode enough patch tables output).1 (PatchedWitnessDecoder.decode enough patch tables output).2 = true ∧
      PatchedWitnessDecoder.decode enough patch tables output ∉ (PatchedWitnessDecoder.base secrets).mall
        (liftTable (PatchedWitnessDecoder.typed tables)) key.2 prior
    rw [publicKey]
    exact winning
  · exact Or.inr exception

/-- The no-release branch uses the same original oracle throughout and
needs no patch-overlap exception. -/
theorem idle_wins (enough : 520 ≤ bound) (client : WitnessBaseReduction.Program bound)
    (tables : FullTables bound) (output : WitnessBaseReduction.Output)
    (produced : evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) client = output)
    (secrets : ProbComp (Fin 113 → Item)) (key : ByteChainSecurity.Key)
    (publicKey : key.2 = fun index => embedTerminal (output.pool index))
    (unique : Function.Injective output.pool) (context : Context) (first : Nat) (pub : Bytes)
    (bounded : WitnessPayloadDecoder.Bounded output.witness) (trace : Transaction.WitnessTrace)
    (valid : trace.Valid ((OraclePrimitives.algorithms tables).environment context) output.pool first pub output.witness)
    (prior : Transcript)
    (notDerived : ∃ payload : Transaction.OracleDisclosure.Payload, payload.Matches trace output.witness ∧
      ¬ payload.Derivable (OraclePrimitives.algorithms tables) prior) :
    WinsFrom (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull tables) key (finish (idle client)) prior := by
  rw [finish_wins, idle_eval enough, produced, full_verify, full_mall]
  change (PatchedWitnessDecoder.base secrets).verify (liftTable (PatchedWitnessDecoder.typed tables)) key.2 _ _ = true ∧
    _ ∉ (PatchedWitnessDecoder.base secrets).mall (liftTable (PatchedWitnessDecoder.typed tables)) key.2 prior
  rw [publicKey]
  have checked := WitnessPayloadDecoder.verified _ output.pool unique context first pub output.witness bounded trace valid secrets
  have checks := (HashChain.verify_iff _ _ _ _ _ _ _ _).mp checked |>.2
  constructor
  · rw [PatchedWitnessDecoder.base, HashChain.verify_iff]
    exact ⟨rfl, checks⟩
  · intro member
    have derived := (HashChain.mem_mall_iff _ _ _ _ _ _ _ _ _).mp member |>.2
    exact WitnessPayloadDecoder.decoded_nonderivable _ output.pool unique context first pub output.witness
      bounded trace valid prior notDerived derived

section Game
variable (enough : 520 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes)
    (fits : ∀ publicKey, blockBound (publicPool publicKey) (55 + level.val) pub ≤ bound)
    (contexts : (Fin 113 → Item) → Before → Context)
    (components : ∀ publicKey before, ComponentFits bound (contexts publicKey before))
    (pre : (Fin 113 → Item) → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (schedule : Fin count → SourceByteBounds.Nonce)
    (post : (Fin 113 → Item) → Prior bound Before → Release count → WitnessBaseReduction.Program bound)

/-- This is an actual public-key-only randomized base adversary. The offer
is sampled independently before any prequery is answered. -/
def adversary : ByteChainSecurity.FullAdversary bound 11 := fun publicKey =>
  tree enough (publicPool publicKey) (55 + level.val) pub (fits publicKey)
    (contexts publicKey) (components publicKey) (pre publicKey) schedule (post publicKey) <$>
      FullSourceSimulation.offered enough level (List.ofFn (id : Fin count → Fin count)) publicKey

theorem adversary_bound (preQueries postQueries : Nat)
    (preBound : ∀ publicKey, IsTotalQueryBound (pre publicKey) preQueries)
    (postBound : ∀ publicKey before release, IsTotalQueryBound (post publicKey before release) postQueries) :
    ∀ publicKey, ∀ selected ∈ support (adversary enough level pub fits contexts components pre schedule post publicKey),
      selected.Within (preQueries + postQueries + 34) := by
  intro publicKey selected present
  simp only [adversary, support_map, Set.mem_image] at present
  obtain ⟨choice, supported, rfl⟩ := present
  apply tree_bound enough (publicPool publicKey) (55 + level.val) pub (fits publicKey)
    (contexts publicKey) (components publicKey) (pre publicKey) schedule (post publicKey) choice
    preQueries postQueries (preBound publicKey) (postBound publicKey)
  intro index offered selected
  rw [selected] at supported
  exact FullSourceSimulation.offered_within enough level _ publicKey index offered supported

/-- One original full-byte base-game bound covers both public emission
branches and idle output. The honest query/request behavior is unchanged;
only final admissibility is permissive. -/
theorem advantage_le (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell))
    (preQueries postQueries : Nat)
    (preBound : ∀ publicKey, IsTotalQueryBound (pre publicKey) preQueries)
    (postBound : ∀ publicKey before release, IsTotalQueryBound (post publicKey before release) postQueries) :
    Pr{let tables ← @uniformSample (FullTables bound) (fullSampler bound);
       let key ← (fullScheme bound enough (PatchedWitnessDecoder.base (KeySampling.idealSecrets permutations))).keygen (liftFull tables);
       let selected ← adversary enough level pub fits contexts components pre schedule post key.2}[
      wins (fullScheme bound enough (PatchedWitnessDecoder.base (KeySampling.idealSecrets permutations)))
        (liftFull tables) key selected] ≤ ByteChainSecurity.securityBound (preQueries + postQueries + 34) :=
  ByteChainSecurity.full_advantage_le bound enough ChainAdapter.allowed permutations (fun _ => true)
    (by decide : 0 < 11) (adversary enough level pub fits contexts components pre schedule post) _
    (adversary_bound enough level pub fits contexts components pre schedule post preQueries postQueries preBound postBound)

end Game
/-- A sampled raw client contains public programs and continuations only.
The distribution may depend on the public key, but never on a hidden table. -/
structure Client (bound count : Nat) (Before : Type) where
  contexts : Before → Context
  components : ∀ before, ComponentFits bound (contexts before)
  pre : OracleComp (SharedBaseQueries.RawSpec bound) Before
  post : Prior bound Before → Release count → WitnessBaseReduction.Program bound

def randomized (enough : 520 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes)
    (fits : ∀ publicKey, blockBound (publicPool publicKey) (55 + level.val) pub ≤ bound)
    (schedule : Fin count → SourceByteBounds.Nonce)
    (clients : (Fin 113 → Item) → ProbComp (Client bound count Before)) : ByteChainSecurity.FullAdversary bound 11 :=
  fun publicKey => do
    let client ← clients publicKey
    adversary enough level pub fits (fun _ => client.contexts) (fun _ => client.components)
      (fun _ => client.pre) schedule (fun _ => client.post) publicKey

theorem randomized_bound (enough : 520 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes)
    (fits : ∀ publicKey, blockBound (publicPool publicKey) (55 + level.val) pub ≤ bound)
    (schedule : Fin count → SourceByteBounds.Nonce)
    (clients : (Fin 113 → Item) → ProbComp (Client bound count Before)) (preQueries postQueries : Nat)
    (preBound : ∀ publicKey client, client ∈ support (clients publicKey) → IsTotalQueryBound client.pre preQueries)
    (postBound : ∀ publicKey client, client ∈ support (clients publicKey) →
      ∀ before release, IsTotalQueryBound (client.post before release) postQueries) :
    ∀ publicKey, ∀ selected ∈ support (randomized enough level pub fits schedule clients publicKey),
      selected.Within (preQueries + postQueries + 34) := by
  intro publicKey selected present
  obtain ⟨client, supported, selectedAt⟩ := mem_support_bind_peel (clients publicKey) _ present
  exact adversary_bound enough level pub fits (fun _ => client.contexts) (fun _ => client.components)
    (fun _ => client.pre) schedule (fun _ => client.post) preQueries postQueries
    (fun _ => preBound publicKey client supported) (fun _ => postBound publicKey client supported)
    publicKey selected selectedAt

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
        (liftFull tables) key selected] ≤ ByteChainSecurity.securityBound (preQueries + postQueries + 34) :=
  ByteChainSecurity.full_advantage_le bound enough ChainAdapter.allowed permutations (fun _ => true)
    (by decide : 0 < 11) (randomized enough level pub fits schedule clients) _
    (randomized_bound enough level pub fits schedule clients preQueries postQueries preBound postBound)

end PQSBImprove.Security.PublicOfferedWitness

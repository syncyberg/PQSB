/- Transfer the actual good public-prefix base event back to the original
full-byte game. The classifier's cached reads preserve goodness, and the
proof-only dummy scan is erased only in the original static-table game.
Neither the public client nor its initial sampler receives hidden tables. -/
import PQSBImprove.Security.BaseClassifierCache

set_option maxRecDepth 4096

noncomputable section
namespace PQSBImprove.Security.BaseClassifierOffered
open OracleComp OracleSpec Introspection.Malleable
open TypedHashChain ByteOracleDomains ByteDoubleHash WitnessBaseReduction
open SourceScanTrace BaseClassifierReads BaseClassifierPublicReads
open LazyDoubleHash DeferredPrivateTables
open scoped ENNReal

variable {bound count : Nat} {Before A : Type}

/-- Raw-byte and split-domain logging have the same return and cache. -/
theorem projection (enough : 520 ≤ bound)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle) (flat : Outside32 bound → Middle)
    (terminal : Input bound → Terminal) (client : OracleComp (SharedBaseQueries.RawSpec bound) A) :
    let raw := (simulateQ (DeferredPrivateTables.answer alpha beta flat)
      (ByteDoubleHash.compile bound (by omega) (OracleScript.compile terminal client).withQueryLog)).run (empty _ _)
    let split := PrefixCounting.observation alpha beta flat (SourceExecution.compileTyped enough terminal client) (empty _ _)
    (raw.1.1, raw.2) = (split.1.1, split.2) := by
  have erased := congrArg (fun program => (simulateQ (DeferredPrivateTables.answer alpha beta flat)
      (ByteDoubleHash.compile bound (by omega : 32 ≤ bound) program)).run (empty _ _))
    (FlatQueryLog.forget_log (OracleScript.compile terminal client))
  simp only [ByteDoubleHash.compile, simulateQ_map, StateT.run_map] at erased
  exact erased.trans (SourceExecution.forget_observation alpha beta flat
    (SourceExecution.compileTyped enough terminal client) (empty _ _))

/-- The event uses the source recovered from this same final good cache. -/
def Accepted (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (terminal : Input bound → Terminal)
    (result : RawTableReduction.Observation bound HonestRequestGame.Result × Cache (Outside32 bound) Middle) : Prop :=
  BaseClassifier.accepted enough secrets
    (liftFull (CompletionExecution.byteSource (by omega : 32 ≤ bound) result.2, terminal)) result.1.1 ∧
      result.2.failed = false

private theorem three_mono {P Q R X Y : Type}
    (first : ProbComp P) (second : ProbComp Q) (third : ProbComp R)
    (left : P → Q → R → X) (right : P → Q → R → Y)
    (event : X → Prop) (other : Y → Prop)
    (implies : ∀ p q r, event (left p q r) → other (right p q r)) :
    Pr{let value ← (do let p ← first; let q ← second; let r ← third; pure (left p q r))}[event value] ≤
      Pr{let value ← (do let p ← first; let q ← second; let r ← third; pure (right p q r))}[other value] := by
  simp only [prEvent_norm]
  apply prEvent_bind_mono_of_support
  intro p _
  apply prEvent_bind_mono_of_support
  intro q _
  exact prEvent_mono third _ _ (implies p q)

private theorem independent_mono {X Y : Type} (enough : 32 ≤ bound)
    (left : OracleComp (byteSpec bound) X) (right : OracleComp (byteSpec bound) Y)
    (event : RawTableReduction.Observation bound X × Cache (Outside32 bound) Middle → Prop)
    (other : RawTableReduction.Observation bound Y × Cache (Outside32 bound) Middle → Prop)
    (implies : ∀ alpha beta flat,
      event ((simulateQ (DeferredPrivateTables.answer alpha beta flat)
        (ByteDoubleHash.compile bound enough left.withQueryLog)).run (empty _ _)) →
      other ((simulateQ (DeferredPrivateTables.answer alpha beta flat)
        (ByteDoubleHash.compile bound enough right.withQueryLog)).run (empty _ _))) :
    Pr{let value ← RawTableReduction.independent enough left}[event value] ≤
      Pr{let value ← RawTableReduction.independent enough right}[other value] := by
  exact three_mono ($ᵗ (Outside32 bound → Middle))
    (@uniformSample (Middle → Middle) RawTableReduction.innerSampler) ($ᵗ (Outside32 bound → Middle))
    (fun alpha beta flat => (simulateQ (DeferredPrivateTables.answer alpha beta flat)
      (ByteDoubleHash.compile bound enough left.withQueryLog)).run (empty _ _))
    (fun alpha beta flat => (simulateQ (DeferredPrivateTables.answer alpha beta flat)
      (ByteDoubleHash.compile bound enough right.withQueryLog)).run (empty _ _)) event other implies

attribute [local irreducible] HonestRequestGame.program HonestRequestSuffix.program

/-- This is a comparison of actual executions under the same independent
private tables. It follows from cache preservation, not an assumed event
implication or conditioning on the generated public key. -/
theorem prefix_le_suffix (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (terminal : Input bound → Terminal) (roots : Fin 113 → Item)
    (family : HonestRequestGame.PublicKey → BaseTree bound)
    (finalReads : ∀ tables : FullTables bound,
      FinalReads enough secrets tables (HonestRequestGame.key enough tables roots)
        (family (HonestRequestGame.key enough tables roots).2)) :
    Pr{let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
        (OracleScript.compile terminal (HonestRequestGame.program enough terminal roots family Requests.empty))}[
      Accepted enough secrets terminal result] ≤
    Pr{let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
        (OracleScript.compile terminal (HonestRequestSuffix.program enough terminal roots family Requests.empty
        (BaseClassifier.program enough)))}[result.1.1 = true ∧ result.2.failed = false] := by
  apply independent_mono
  intro alpha beta flat accepted
  have before := projection enough alpha beta flat terminal
    (HonestRequestGame.program enough terminal roots family Requests.empty)
  have after := projection enough alpha beta flat terminal
    (HonestRequestSuffix.program enough terminal roots family Requests.empty (BaseClassifier.program enough))
  have beforeValue := congrArg Prod.fst before
  have beforeCache := congrArg Prod.snd before
  have afterValue := congrArg Prod.fst after
  have afterCache := congrArg Prod.snd after
  dsimp only [Accepted] at accepted
  rw [beforeValue, beforeCache] at accepted
  rw [afterValue, afterCache]
  have exactRun := BaseClassifierCache.suffix_generated enough secrets alpha beta flat terminal roots family
    finalReads accepted.2
  exact ⟨exactRun.1.mpr accepted.1, exactRun.2.2⟩

/-- Actual public tree support is sufficient for the reverse law. No bound
is required on a proof-only dummy tree; it can be erased on the original
static-table side before applying the public adversary bound. -/
theorem full_reverse (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (publicAdversary : ByteChainSecurity.FullAdversary bound 11)
    (readSupport : ∀ (tables : FullTables bound) (key : ByteChainSecurity.Key) (tree : BaseTree bound),
      tree ∈ support (publicAdversary key.2) → FinalReads enough secrets tables key tree) :
    Pr{let terminal ← $ᵗ (Input bound → Terminal);
       let roots ← secrets; let family ← Fintype.mPi publicAdversary;
       let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
         (OracleScript.compile terminal (HonestRequestGame.program enough terminal roots family Requests.empty))}[
      Accepted enough secrets terminal result] ≤
    Pr{let tables ← @uniformSample (FullTables bound) (fullSampler bound);
       let key ← (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).keygen (liftFull tables);
       let tree ← publicAdversary key.2}[
      wins (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull tables) key tree] := by
  have suffix := HonestRequestSuffix.full_randomized_reverse enough secrets publicAdversary Requests.empty
    (BaseClassifier.program enough) (fun _ value => value = true)
  simp only [BaseClassifier.classified_wins] at suffix
  refine le_trans ?_ suffix
  apply prEvent_bind_mono_of_support
  intro terminal _
  apply prEvent_bind_mono_of_support
  intro roots _
  apply prEvent_bind_mono_of_support
  intro family supported
  apply prefix_le_suffix enough secrets terminal roots family
  intro tables
  exact readSupport tables (HonestRequestGame.key enough tables roots) _
    (mem_support_mPi _ _ supported _)

section Public
open Selection Segwit Sighash CanonicalFields

variable (enough : 520 ≤ bound) (level : SourceSimulation.Level) (pub : Bytes)
    (fits : ∀ publicKey, blockBound (FullChallengeProgram.publicPool publicKey) (55 + level.val) pub ≤ bound)
    (schedule : Fin count → SourceByteBounds.Nonce)
    (clients : (Fin 113 → Item) → ProbComp (PublicOfferedWitness.Client bound count Before))

theorem public_reads (secrets : ProbComp (Fin 113 → Item))
    (tables : FullTables bound) (key : ByteChainSecurity.Key) (tree : BaseTree bound)
    (present : tree ∈ support (PublicOfferedWitness.randomized enough level pub fits schedule clients key.2)) :
    FinalReads enough secrets tables key tree := by
  obtain ⟨client, _, selected⟩ := mem_support_bind_peel (clients key.2) _ present
  simp only [PublicOfferedWitness.adversary, support_map, Set.mem_image] at selected
  obtain ⟨choice, _, rfl⟩ := selected
  exact public_tree enough secrets tables key _ _ _ _ _ _ _ _ _ _

theorem dummy_reads (secrets : ProbComp (Fin 113 → Item))
    (tables : FullTables bound) (key : ByteChainSecurity.Key) (tree : BaseTree bound)
    (present : tree ∈ support (DummyOfferedWitness.randomized enough level pub fits schedule clients key.2)) :
    FinalReads enough secrets tables key tree := by
  obtain ⟨client, _, selected⟩ := mem_support_bind_peel (clients key.2) _ present
  simp only [support_map, Set.mem_image] at selected
  obtain ⟨choice, _, rfl⟩ := selected
  exact dummy_tree enough secrets tables key _ _ _ _ _ _ _ _ _ _

/-- The actual good recovered-source base event is bounded without adding
classifier, honest-service, or dummy-scan calls to the adversary budget. -/
theorem public_bound (permutations : ProbComp (Equiv.Perm Generator.KeyMaterial.Cell))
    (preQueries postQueries : Nat)
    (preBound : ∀ publicKey client, client ∈ support (clients publicKey) → IsTotalQueryBound client.pre preQueries)
    (postBound : ∀ publicKey client, client ∈ support (clients publicKey) →
      ∀ before release, IsTotalQueryBound (client.post before release) postQueries) :
    Pr{let terminal ← $ᵗ (Input bound → Terminal);
       let roots ← KeySampling.idealSecrets permutations;
       let family ← Fintype.mPi (PublicOfferedWitness.randomized enough level pub fits schedule clients);
       let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
         (OracleScript.compile terminal (HonestRequestGame.program enough terminal roots family Requests.empty))}[
      Accepted enough (KeySampling.idealSecrets permutations) terminal result] ≤
      ByteChainSecurity.securityBound (preQueries + postQueries + 34) :=
  (full_reverse enough (KeySampling.idealSecrets permutations) _
    (public_reads enough level pub fits schedule clients (KeySampling.idealSecrets permutations))).trans
    (PublicOfferedWitness.randomized_advantage_le enough level pub fits schedule clients
      permutations preQueries postQueries preBound postBound)

/-- The discarded scan is executed in the ideal comparison, then erased
exactly in the original static-table game. Its length causes no base-bound
query charge; only the erased public adversary receives a query budget. -/
theorem dummy_bound (permutations : ProbComp (Equiv.Perm Generator.KeyMaterial.Cell))
    (preQueries postQueries : Nat)
    (preBound : ∀ publicKey client, client ∈ support (clients publicKey) → IsTotalQueryBound client.pre preQueries)
    (postBound : ∀ publicKey client, client ∈ support (clients publicKey) →
      ∀ before release, IsTotalQueryBound (client.post before release) postQueries) :
    Pr{let terminal ← $ᵗ (Input bound → Terminal);
       let roots ← KeySampling.idealSecrets permutations;
       let family ← Fintype.mPi (DummyOfferedWitness.randomized enough level pub fits schedule clients);
       let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
         (OracleScript.compile terminal (HonestRequestGame.program enough terminal roots family Requests.empty))}[
      Accepted enough (KeySampling.idealSecrets permutations) terminal result] ≤
      ByteChainSecurity.securityBound (preQueries + postQueries + 34) :=
  (full_reverse enough (KeySampling.idealSecrets permutations) _
    (dummy_reads enough level pub fits schedule clients (KeySampling.idealSecrets permutations))).trans
    (DummyOfferedWitness.randomized_advantage_le enough level pub fits schedule clients
      permutations preQueries postQueries preBound postBound)

end Public

end PQSBImprove.Security.BaseClassifierOffered

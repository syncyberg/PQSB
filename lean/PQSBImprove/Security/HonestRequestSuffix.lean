/- A proof-service classifier can inspect the returned honest key and
base-game outcome by executing real shared-oracle queries. Its full raw
evaluation is retained in the original game. The public adversary is still
sampled from its public key only; the classifier is an internal game service,
not an additional input or free oracle for that adversary.

The reverse law requires good state AFTER this actual suffix. It deliberately
does not infer suffix goodness from an earlier good state. A concrete cached
classifier must separately prove that its repeated reads preserve the cache.
No query budget is assigned to the proof-service suffix here. -/
import PQSBImprove.Security.HonestRequestGame

noncomputable section
namespace PQSBImprove.Security.HonestRequestSuffix
open OracleComp OracleSpec Introspection.Malleable
open TypedHashChain ByteOracleDomains WitnessBaseReduction HonestRequestGame
open scoped ENNReal

variable {bound : Nat} {Output : Type}

abbrev Classifier (bound : Nat) (Output : Type) :=
  HonestRequestGame.Result → OracleComp (SharedBaseQueries.RawSpec bound) Output

def program (enough : 520 ≤ bound) (terminal : ByteDoubleHash.Input bound → Terminal)
    (roots : Fin 113 → Item) (family : PublicKey → BaseTree bound) (prior : Transcript)
    (classifier : Classifier bound Output) : OracleComp (SharedBaseQueries.RawSpec bound) Output :=
  HonestRequestGame.program enough terminal roots family prior >>= classifier

def classified (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (tables : FullTables bound) (actualKey : ByteChainSecurity.Key)
    (tree : BaseTree bound) (prior : Transcript) (classifier : Classifier bound Output) : Output :=
  evalWithAnswerFn (QueryImpl.ofFn (liftFull tables))
    (classifier (actualKey, run (fullScheme bound enough (PatchedWitnessDecoder.base secrets))
      (liftFull tables) actualKey tree prior))

/-- The suffix executes under the same original raw table as setup,
public queries and the honest signing service. -/
theorem program_eval (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (tables : FullTables bound) (roots : Fin 113 → Item)
    (family : PublicKey → BaseTree bound) (prior : Transcript) (classifier : Classifier bound Output) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (program enough tables.2 roots family prior classifier) =
      classified enough secrets tables (key enough tables roots) (family (key enough tables roots).2) prior classifier := by
  rw [program, evalWithAnswerFn_bind, HonestRequestGame.program_eval enough secrets]
  rfl

/-- Literal compiled-program equality retains both the original physical
prefix and every actual classifier query, including repeated accesses. -/
theorem program_compile (enough : 520 ≤ bound) (terminal : ByteDoubleHash.Input bound → Terminal)
    (roots : Fin 113 → Item) (family : PublicKey → BaseTree bound) (prior : Transcript)
    (classifier : Classifier bound Output) :
    OracleScript.compile terminal (program enough terminal roots family prior classifier) =
      (do let result ← OracleScript.compile terminal (HonestRequestGame.program enough terminal roots family prior)
          OracleScript.compile terminal (classifier result)) := by
  simp only [program, OracleScript.compile, simulateQ_bind]

theorem reverse_event (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (terminal : ByteDoubleHash.Input bound → Terminal) (roots : Fin 113 → Item)
    (family : PublicKey → BaseTree bound) (prior : Transcript)
    (classifier : Classifier bound Output) (event : Output → Prop) :
    Pr{let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
        (OracleScript.compile terminal (program enough terminal roots family prior classifier))}[
      event result.1.1 ∧ result.2.failed = false] ≤
      Pr{let source ← $ᵗ (ByteDoubleHash.Input bound → Middle)}[
        event (classified enough secrets (source, terminal) (key enough (source, terminal) roots)
          (family (key enough (source, terminal) roots).2) prior classifier)] := by
  have compared := DummyPrefix.independent_good_le_raw (by omega : 32 ≤ bound)
    (OracleScript.compile terminal (program enough terminal roots family prior classifier)) (fun result => event result.1)
  simpa only [PrivateQueryBound.observe, OracleScript.compile_eval, program_eval enough secrets] using compared

/-- A source-dependent classifier remains an actual program in both
experiments. Only the public tree family is commuted past the oracle draw. -/
theorem raw_law (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (terminal : ByteDoubleHash.Input bound → Terminal)
    (publicAdversary : ByteChainSecurity.FullAdversary bound 11) (prior : Transcript)
    (classifier : Classifier bound Output) :
    (do let roots ← secrets
        let family ← Fintype.mPi publicAdversary
        let source ← $ᵗ (ByteDoubleHash.Input bound → Middle)
        pure (classified enough secrets (source, terminal) (key enough (source, terminal) roots)
          (family (key enough (source, terminal) roots).2) prior classifier)) =ᵈ
      (do let source ← $ᵗ (ByteDoubleHash.Input bound → Middle)
          let actualKey ← (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).keygen
            (liftFull (source, terminal))
          let tree ← publicAdversary actualKey.2
          pure (classified enough secrets (source, terminal) actualKey tree prior classifier)) := by
  have marginal := EvalDistEq.bind_right (mx := secrets) (fun roots =>
    family_selection publicAdversary ($ᵗ (ByteDoubleHash.Input bound → Middle))
      (fun source => (key enough (source, terminal) roots).2)
      (fun source tree => classified enough secrets (source, terminal) (key enough (source, terminal) roots)
        tree prior classifier))
  refine marginal.trans ((EvalDistEq.bind_bind_swap _ _ _).trans ?_)
  apply EvalDistEq.bind_right
  intro source
  rw [keygen]
  simp only [bind_map_left]
  exact .refl _

theorem randomized_reverse (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (terminal : ByteDoubleHash.Input bound → Terminal)
    (publicAdversary : ByteChainSecurity.FullAdversary bound 11) (prior : Transcript)
    (classifier : Classifier bound Output) (event : Output → Prop) :
    Pr{let roots ← secrets; let family ← Fintype.mPi publicAdversary;
       let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
         (OracleScript.compile terminal (program enough terminal roots family prior classifier))}[
      event result.1.1 ∧ result.2.failed = false] ≤
      Pr{let source ← $ᵗ (ByteDoubleHash.Input bound → Middle);
         let actualKey ← (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).keygen
           (liftFull (source, terminal));
         let tree ← publicAdversary actualKey.2}[
        event (classified enough secrets (source, terminal) actualKey tree prior classifier)] := by
  have comparison :
      Pr{let roots ← secrets; let family ← Fintype.mPi publicAdversary;
         let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
           (OracleScript.compile terminal (program enough terminal roots family prior classifier))}[
        event result.1.1 ∧ result.2.failed = false] ≤
        Pr{let roots ← secrets; let family ← Fintype.mPi publicAdversary;
           let source ← $ᵗ (ByteDoubleHash.Input bound → Middle)}[
          event (classified enough secrets (source, terminal) (key enough (source, terminal) roots)
            (family (key enough (source, terminal) roots).2) prior classifier)] := by
    apply prEvent_bind_mono_of_support
    intro roots _
    apply prEvent_bind_mono_of_support
    intro family _
    exact reverse_event enough secrets terminal roots family prior classifier event
  refine comparison.trans_eq ?_
  simpa only [prEvent_norm, bind_assoc, pure_bind] using
    (raw_law enough secrets terminal publicAdversary prior classifier).prEvent_eq event

private theorem pair_law {A B : Type} [SampleableType A] [SampleableType B]
    (sampler : SampleableType (A × B)) :
    (do let first ← $ᵗ A; let second ← $ᵗ B; pure (first, second)) =ᵈ
      @uniformSample (A × B) sampler := by
  let : SampleableType (A × B) := sampler
  exact SampleableType.evalDistEq_uniformSample_pair_of_bijective
    (f := Prod.mk (α := A) (β := B)) Function.bijective_id

theorem full_raw_law (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (publicAdversary : ByteChainSecurity.FullAdversary bound 11) (prior : Transcript)
    (classifier : Classifier bound Output) :
    (do let terminal ← $ᵗ (ByteDoubleHash.Input bound → Terminal)
        let source ← $ᵗ (ByteDoubleHash.Input bound → Middle)
        let actualKey ← (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).keygen
          (liftFull (source, terminal))
        let tree ← publicAdversary actualKey.2
        pure (terminal, classified enough secrets (source, terminal) actualKey tree prior classifier)) =ᵈ
      (do let tables ← @uniformSample (FullTables bound) (fullSampler bound)
          let actualKey ← (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).keygen (liftFull tables)
          let tree ← publicAdversary actualKey.2
          pure (tables.2, classified enough secrets tables actualKey tree prior classifier)) := by
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  have paired := (pair_law (A := ByteDoubleHash.Input bound → Middle)
    (B := ByteDoubleHash.Input bound → Terminal) (fullSampler bound)).bind_left
    (fun tables => do
      let actualKey ← (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).keygen (liftFull tables)
      let tree ← publicAdversary actualKey.2
      pure (tables.2, classified enough secrets tables actualKey tree prior classifier))
  simpa only [bind_assoc, pure_bind] using paired

/-- Final-good is checked after the suffix. Concrete applications must
derive its preservation from actual cached reads or pay a justified loss;
earlier goodness alone is not a premise of this comparison. -/
theorem full_randomized_reverse (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (publicAdversary : ByteChainSecurity.FullAdversary bound 11) (prior : Transcript)
    (classifier : Classifier bound Output)
    (event : (ByteDoubleHash.Input bound → Terminal) → Output → Prop) :
    Pr{let terminal ← $ᵗ (ByteDoubleHash.Input bound → Terminal);
       let roots ← secrets; let family ← Fintype.mPi publicAdversary;
       let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
         (OracleScript.compile terminal (program enough terminal roots family prior classifier))}[
      event terminal result.1.1 ∧ result.2.failed = false] ≤
      Pr{let tables ← @uniformSample (FullTables bound) (fullSampler bound);
         let actualKey ← (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).keygen (liftFull tables);
         let tree ← publicAdversary actualKey.2}[
        event tables.2 (classified enough secrets tables actualKey tree prior classifier)] := by
  have comparison :
      Pr{let terminal ← $ᵗ (ByteDoubleHash.Input bound → Terminal);
         let roots ← secrets; let family ← Fintype.mPi publicAdversary;
         let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
           (OracleScript.compile terminal (program enough terminal roots family prior classifier))}[
        event terminal result.1.1 ∧ result.2.failed = false] ≤
        Pr{let terminal ← $ᵗ (ByteDoubleHash.Input bound → Terminal);
           let source ← $ᵗ (ByteDoubleHash.Input bound → Middle);
           let actualKey ← (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).keygen
             (liftFull (source, terminal));
           let tree ← publicAdversary actualKey.2}[
          event terminal (classified enough secrets (source, terminal) actualKey tree prior classifier)] := by
    apply prEvent_bind_mono_of_support
    intro terminal _
    exact randomized_reverse enough secrets terminal publicAdversary prior classifier (event terminal)
  refine comparison.trans_eq ?_
  simpa only [prEvent_norm, bind_assoc, pure_bind] using
    (full_raw_law enough secrets publicAdversary prior classifier).prEvent_eq (fun result => event result.1 result.2)

end PQSBImprove.Security.HonestRequestSuffix

/- Retain actual generated key computation and public adversary sampling in
the reverse shared-oracle comparison. The physical interpreter reads all
113 roots, derives the public key from those replies and the terminal table,
then executes the same honest request service. Roots and setup receipts are
internal to that interpreter and never inputs to the public tree sampler.

A finite family of public trees is sampled independently before the oracle.
Only its coordinate at the actual public key is used; the exact marginal law
recovers the original randomized adversary. Tree outputs need not be finite.
The reverse comparison concerns predicates of actual returned data. It does
not replace an oracle-dependent winning test by an assumed event implication. -/
import PQSBImprove.Security.HonestRequestProgram
import PQSBImprove.Security.GeneratedSourcePrephase

noncomputable section
namespace PQSBImprove.Security.HonestRequestGame
open OracleComp OracleSpec Introspection.Malleable
open TypedHashChain ByteOracleDomains WitnessBaseReduction
open scoped ENNReal

abbrev PublicKey := Fin 113 → Item
abbrev Outcome := Option ((Fin 11 → Selections) × (Fin 11 → Values) × Transcript)
abbrev Result := ByteChainSecurity.Key × Outcome

variable {bound : Nat}

/-- The index type is finite, while a sampled public tree may be infinite
as a type. Each particular sampled tree remains an ordinary finite program. -/
theorem family_read {Index Draw : Type} [Fintype Index]
    (draw : Index → ProbComp Draw) (index : Index) :
    (Function.eval index <$> Fintype.mPi draw) =ᵈ draw index := by
  let : MeasurableSpace Draw := ⊤
  apply EvalDistEq.of_evalDist_eq
  rw [evalDist_map _ (measurable_pi_apply index)]
  exact evalDist_map_eval_mPi draw (fun _ => evalDist_apply_univ_eq_one _) index

theorem family_read_output {Index Draw Output : Type} [Fintype Index]
    (draw : Index → ProbComp Draw) (index : Index) (finish : Draw → Output) :
    (do let family ← Fintype.mPi draw
        pure (finish (family index))) =ᵈ
      (do let value ← draw index
          pure (finish value)) := by
  have law := (family_read draw index).map finish
  simpa only [Functor.map_map, Function.comp_def, Function.eval,
    map_eq_bind_pure_comp, bind_assoc, pure_bind] using law

/-- An independently pre-sampled family may be selected at a key computed
from the later oracle experiment. No conditioning on that key is used. -/
theorem family_selection {Index Draw State Output : Type} [Fintype Index]
    (draw : Index → ProbComp Draw) (states : ProbComp State) (index : State → Index)
    (finish : State → Draw → Output) :
    (do let family ← Fintype.mPi draw
        let state ← states
        pure (finish state (family (index state)))) =ᵈ
      (do let state ← states
          let value ← draw (index state)
          pure (finish state value)) := by
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  apply EvalDistEq.bind_right
  intro state
  exact family_read_output draw (index state) (finish state)

/-- A malformed loader list has an explicit total fallback. Actual loader
executions have exactly 113 replies, so this fallback is never selected. -/
def tags (values : List Middle) : Fin 113 → Middle :=
  fun index => values[index.val]?.getD (fun _ => 0)

theorem tags_ofFn (values : Fin 113 → Middle) : tags (List.ofFn values) = values := by
  funext index
  unfold tags
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using index.isLt)]
  simp only [List.getElem_ofFn, Option.getD_some]

def publicKey (enough : 520 ≤ bound) (terminal : ByteDoubleHash.Input bound → Terminal)
    (values : Fin 113 → Middle) : PublicKey :=
  fun index => embedTerminal (terminal (widen enough (embedMiddle (values index))))

def key (enough : 520 ≤ bound) (tables : FullTables bound) (roots : Fin 113 → Item) :
    ByteChainSecurity.Key :=
  (roots, publicKey enough tables.2 (fun index => tables.1 (widen enough (roots index))))

theorem key_commit (enough : 520 ≤ bound) (tables : FullTables bound) (roots : Fin 113 → Item) :
    (key enough tables roots).2 =
      HashChain.commit (FullSourceSimulation.restrict enough (liftFull tables)) roots := rfl

/-- The original scheme's key generator is unchanged, including its
unconditioned secret distribution. -/
theorem keygen (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (tables : FullTables bound) :
    (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).keygen (liftFull tables) =
      key enough tables <$> secrets := by
  change (PatchedWitnessDecoder.base secrets).keygen
    (fun query => liftFull tables ((ByteOracleDomains.queryEquiv bound enough).symm (.inl query))) = _
  rw [FullSourceSimulation.restricted]
  simp only [PatchedWitnessDecoder.base, HashChain.keygen_eq, map_eq_bind_pure_comp]
  rfl

/-- The public family is fixed independently of all hidden tables. Only
the public key derived from actual setup replies selects its coordinate. -/
def program (enough : 520 ≤ bound) (terminal : ByteDoubleHash.Input bound → Terminal)
    (roots : Fin 113 → Item) (family : PublicKey → BaseTree bound) (prior : Transcript) :
    OracleComp (SharedBaseQueries.RawSpec bound) Result := do
  let replies ← GeneratedSourcePrephase.load (List.ofFn fun index => widen enough (roots index))
  let actualKey := (roots, publicKey enough terminal (tags replies))
  let result ← HonestRequestProgram.adversary enough actualKey (family actualKey.2) prior
  pure (actualKey, result)

/-- Compiling the interpreter retains the literal root-scan prefix. Its
answer-dependent suffix receives the actual replies, not a supplied table
or a replacement public key. -/
theorem program_compile (enough : 520 ≤ bound) (terminal : ByteDoubleHash.Input bound → Terminal)
    (roots : Fin 113 → Item) (family : PublicKey → BaseTree bound) (prior : Transcript) :
    OracleScript.compile terminal (program enough terminal roots family prior) =
      (do let replies ← GeneratedPool.rawScan (List.ofFn fun index => widen enough (roots index))
          let actualKey := (roots, publicKey enough terminal (tags replies))
          let result ← OracleScript.compile terminal
            (HonestRequestProgram.adversary enough actualKey (family actualKey.2) prior)
          pure (actualKey, result)) := by
  simp only [program, OracleScript.compile, simulateQ_bind, simulateQ_pure]
  rw [show simulateQ (OracleScript.route terminal)
      (GeneratedSourcePrephase.load (List.ofFn fun index => widen enough (roots index))) =
        GeneratedPool.rawScan (List.ofFn fun index => widen enough (roots index)) from
    GeneratedSourcePrephase.compile_load terminal _]

theorem program_eval (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (tables : FullTables bound) (roots : Fin 113 → Item)
    (family : PublicKey → BaseTree bound) (prior : Transcript) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (program enough tables.2 roots family prior) =
      (key enough tables roots, run (fullScheme bound enough (PatchedWitnessDecoder.base secrets))
        (liftFull tables) (key enough tables roots) (family (key enough tables roots).2) prior) := by
  simp only [program, evalWithAnswerFn_bind, GeneratedSourcePrephase.load_eval,
    List.map_ofFn, tags_ofFn, evalWithAnswerFn_pure,
    HonestRequestProgram.adversary_eval enough secrets]
  rfl

/-- A generated physical program is compared before any hidden table is
fixed as an input to a public adversary. The full key and final honest
request transcript remain in the returned event. -/
theorem reverse_event (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (terminal : ByteDoubleHash.Input bound → Terminal) (roots : Fin 113 → Item)
    (family : PublicKey → BaseTree bound) (prior : Transcript) (event : Result → Prop) :
    Pr{let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
        (OracleScript.compile terminal (program enough terminal roots family prior))}[
        event result.1.1 ∧ result.2.failed = false] ≤
      Pr{let source ← $ᵗ (ByteDoubleHash.Input bound → Middle)}[
        event (key enough (source, terminal) roots,
          run (fullScheme bound enough (PatchedWitnessDecoder.base secrets))
            (liftFull (source, terminal)) (key enough (source, terminal) roots)
            (family (key enough (source, terminal) roots).2) prior)] := by
  have compared := DummyPrefix.independent_good_le_raw (by omega : 32 ≤ bound)
    (OracleScript.compile terminal (program enough terminal roots family prior)) (fun result => event result.1)
  simpa only [PrivateQueryBound.observe, OracleScript.compile_eval, program_eval enough secrets] using compared

/-- The raw-table presentation is exactly the original keygen followed by
the public-key-only randomized adversary, including arbitrary prior requests. -/
theorem raw_law (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (terminal : ByteDoubleHash.Input bound → Terminal)
    (publicAdversary : ByteChainSecurity.FullAdversary bound 11) (prior : Transcript) :
    (do let roots ← secrets
        let family ← Fintype.mPi publicAdversary
        let source ← $ᵗ (ByteDoubleHash.Input bound → Middle)
        pure (key enough (source, terminal) roots,
          run (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull (source, terminal))
            (key enough (source, terminal) roots) (family (key enough (source, terminal) roots).2) prior)) =ᵈ
      (do let source ← $ᵗ (ByteDoubleHash.Input bound → Middle)
          let actualKey ← (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).keygen
            (liftFull (source, terminal))
          let tree ← publicAdversary actualKey.2
          pure (actualKey, run (fullScheme bound enough (PatchedWitnessDecoder.base secrets))
            (liftFull (source, terminal)) actualKey tree prior)) := by
  have marginal := EvalDistEq.bind_right (mx := secrets) (fun roots =>
    family_selection publicAdversary ($ᵗ (ByteDoubleHash.Input bound → Middle))
      (fun source => (key enough (source, terminal) roots).2)
      (fun source tree => (key enough (source, terminal) roots,
        run (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull (source, terminal))
          (key enough (source, terminal) roots) tree prior)))
  refine marginal.trans ((EvalDistEq.bind_bind_swap _ _ _).trans ?_)
  apply EvalDistEq.bind_right
  intro source
  rw [keygen]
  simp only [bind_map_left]
  exact .refl _

/-- The reverse good-branch comparison retains the unconditioned secret
sampler, actual generated public key, randomized public tree, all replies
and final request transcript. Only the raw SHA table is resampled by the
proved lazy-oracle law; no setup-conditioned base bound is applied. -/
theorem randomized_reverse (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (terminal : ByteDoubleHash.Input bound → Terminal)
    (publicAdversary : ByteChainSecurity.FullAdversary bound 11) (prior : Transcript)
    (event : Result → Prop) :
    Pr{let roots ← secrets; let family ← Fintype.mPi publicAdversary;
       let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
         (OracleScript.compile terminal (program enough terminal roots family prior))}[
      event result.1.1 ∧ result.2.failed = false] ≤
      Pr{let source ← $ᵗ (ByteDoubleHash.Input bound → Middle);
         let actualKey ← (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).keygen
           (liftFull (source, terminal));
         let tree ← publicAdversary actualKey.2}[
        event (actualKey, run (fullScheme bound enough (PatchedWitnessDecoder.base secrets))
          (liftFull (source, terminal)) actualKey tree prior)] := by
  have comparison :
      Pr{let roots ← secrets; let family ← Fintype.mPi publicAdversary;
         let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
           (OracleScript.compile terminal (program enough terminal roots family prior))}[
        event result.1.1 ∧ result.2.failed = false] ≤
        Pr{let roots ← secrets; let family ← Fintype.mPi publicAdversary;
           let source ← $ᵗ (ByteDoubleHash.Input bound → Middle)}[
          event (key enough (source, terminal) roots,
            run (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull (source, terminal))
              (key enough (source, terminal) roots) (family (key enough (source, terminal) roots).2) prior)] := by
    apply prEvent_bind_mono_of_support
    intro roots _
    apply prEvent_bind_mono_of_support
    intro family _
    exact reverse_event enough secrets terminal roots family prior event
  refine comparison.trans_eq ?_
  simpa only [prEvent_norm, bind_assoc, pure_bind] using
    (raw_law enough secrets terminal publicAdversary prior).prEvent_eq event

private theorem pair_law {A B : Type} [SampleableType A] [SampleableType B]
    (sampler : SampleableType (A × B)) :
    (do let first ← $ᵗ A; let second ← $ᵗ B; pure (first, second)) =ᵈ
      @uniformSample (A × B) sampler := by
  let : SampleableType (A × B) := sampler
  exact SampleableType.evalDistEq_uniformSample_pair_of_bijective
    (f := Prod.mk (α := A) (β := B)) Function.bijective_id

/-- The separate SHA and RIPEMD draws recover the exact sampler used by
the proved full-byte base game. Concrete finite enumerations stay opaque. -/
theorem full_raw_law (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (publicAdversary : ByteChainSecurity.FullAdversary bound 11) (prior : Transcript) :
    (do let terminal ← $ᵗ (ByteDoubleHash.Input bound → Terminal)
        let source ← $ᵗ (ByteDoubleHash.Input bound → Middle)
        let actualKey ← (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).keygen
          (liftFull (source, terminal))
        let tree ← publicAdversary actualKey.2
        pure (terminal, actualKey, run (fullScheme bound enough (PatchedWitnessDecoder.base secrets))
          (liftFull (source, terminal)) actualKey tree prior)) =ᵈ
      (do let tables ← @uniformSample (FullTables bound) (fullSampler bound)
          let actualKey ← (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).keygen (liftFull tables)
          let tree ← publicAdversary actualKey.2
          pure (tables.2, actualKey, run (fullScheme bound enough (PatchedWitnessDecoder.base secrets))
            (liftFull tables) actualKey tree prior)) := by
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  have paired := (pair_law (A := ByteDoubleHash.Input bound → Middle)
    (B := ByteDoubleHash.Input bound → Terminal) (fullSampler bound)).bind_left
    (fun tables => do
      let actualKey ← (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).keygen (liftFull tables)
      let tree ← publicAdversary actualKey.2
      pure (tables.2, actualKey, run (fullScheme bound enough (PatchedWitnessDecoder.base secrets))
        (liftFull tables) actualKey tree prior))
  simpa only [bind_assoc, pure_bind] using paired

/-- The original joint full-table/keygen/public-adversary experiment is
retained on the right. The terminal table may enter the observed event;
the SHA table is accessible only through actual interpreter replies. -/
theorem full_randomized_reverse (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (publicAdversary : ByteChainSecurity.FullAdversary bound 11) (prior : Transcript)
    (event : (ByteDoubleHash.Input bound → Terminal) → Result → Prop) :
    Pr{let terminal ← $ᵗ (ByteDoubleHash.Input bound → Terminal);
       let roots ← secrets; let family ← Fintype.mPi publicAdversary;
       let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
         (OracleScript.compile terminal (program enough terminal roots family prior))}[
      event terminal result.1.1 ∧ result.2.failed = false] ≤
      Pr{let tables ← @uniformSample (FullTables bound) (fullSampler bound);
         let actualKey ← (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).keygen (liftFull tables);
         let tree ← publicAdversary actualKey.2}[
        event tables.2 (actualKey, run (fullScheme bound enough (PatchedWitnessDecoder.base secrets))
          (liftFull tables) actualKey tree prior)] := by
  have comparison :
      Pr{let terminal ← $ᵗ (ByteDoubleHash.Input bound → Terminal);
         let roots ← secrets; let family ← Fintype.mPi publicAdversary;
         let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
           (OracleScript.compile terminal (program enough terminal roots family prior))}[
        event terminal result.1.1 ∧ result.2.failed = false] ≤
        Pr{let terminal ← $ᵗ (ByteDoubleHash.Input bound → Terminal);
           let source ← $ᵗ (ByteDoubleHash.Input bound → Middle);
           let actualKey ← (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).keygen
             (liftFull (source, terminal));
           let tree ← publicAdversary actualKey.2}[
          event terminal (actualKey, run (fullScheme bound enough (PatchedWitnessDecoder.base secrets))
            (liftFull (source, terminal)) actualKey tree prior)] := by
    apply prEvent_bind_mono_of_support
    intro terminal _
    exact randomized_reverse enough secrets terminal publicAdversary prior (event terminal)
  refine comparison.trans_eq ?_
  simpa only [prEvent_norm, bind_assoc, pure_bind] using
    (full_raw_law enough secrets publicAdversary prior).prEvent_eq (fun result => event result.1 result.2)

end PQSBImprove.Security.HonestRequestGame

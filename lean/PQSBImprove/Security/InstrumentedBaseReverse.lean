/- Reverse comparison permits proof-only terminal-parameterized tree
instrumentation. It is erased in the original static game before the public
family is marginalized. The actual bounded adversary is never supplied the
terminal table, secret roots, or private SHA tables. -/
import PQSBImprove.Security.BaseClassifierOffered

noncomputable section
namespace PQSBImprove.Security.InstrumentedBaseReverse
open OracleComp OracleSpec Introspection.Malleable
open TypedHashChain ByteOracleDomains ByteDoubleHash WitnessBaseReduction
open BaseClassifierPublicReads
open scoped ENNReal

variable {bound : Nat}

abbrev Instrument (bound : Nat) :=
  (Input bound → Terminal) → HonestRequestGame.PublicKey → BaseTree bound → BaseTree bound

/-- Exact return/transcript erasure is stronger than a winning-event
implication, and is checked for every original static source. -/
def Erases (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (instrument : Instrument bound) : Prop :=
  ∀ (tables : FullTables bound) (key : ByteChainSecurity.Key) (tree : BaseTree bound),
    run (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull tables) key
      (instrument tables.2 key.2 tree) Requests.empty =
    run (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull tables) key tree Requests.empty

theorem fixed_reverse (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (terminal : Input bound → Terminal) (roots : Fin 113 → Item)
    (family : HonestRequestGame.PublicKey → BaseTree bound) (instrument : Instrument bound)
    (erases : Erases enough secrets instrument)
    (reads : ∀ tables : FullTables bound,
      FinalReads enough secrets tables (HonestRequestGame.key enough tables roots)
        (instrument terminal (HonestRequestGame.key enough tables roots).2
          (family (HonestRequestGame.key enough tables roots).2))) :
    Pr{let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
        (OracleScript.compile terminal (HonestRequestGame.program enough terminal roots
          (fun publicKey => instrument terminal publicKey (family publicKey)) Requests.empty))}[
      BaseClassifierOffered.Accepted enough secrets terminal result] ≤
    Pr{let source ← $ᵗ (Input bound → Middle)}[
      HonestRequestSuffix.classified enough secrets (source, terminal) (HonestRequestGame.key enough (source, terminal) roots)
        (family (HonestRequestGame.key enough (source, terminal) roots).2) Requests.empty (BaseClassifier.program enough) = true] := by
  have extended := BaseClassifierOffered.prefix_le_suffix enough secrets terminal roots
    (fun publicKey => instrument terminal publicKey (family publicKey))
    reads
  have reverse := HonestRequestSuffix.reverse_event enough secrets terminal roots
    (fun publicKey => instrument terminal publicKey (family publicKey)) Requests.empty
    (BaseClassifier.program enough) (fun value => value = true)
  refine extended.trans (reverse.trans_eq ?_)
  apply prEvent_congr
  intro source
  simp only [BaseClassifier.classified_wins, wins, erases (source, terminal)]

/-- The independent public family is selected before SHA replies are known.
Instrumentation is erased before that family is marginalized at the actual
public key. Its terminal parameter never reaches the public sampler. -/
theorem randomized_reverse (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (terminal : Input bound → Terminal) (publicAdversary : ByteChainSecurity.FullAdversary bound 11)
    (instrument : Instrument bound) (erases : Erases enough secrets instrument)
    (reads : ∀ (tables : FullTables bound) (key : ByteChainSecurity.Key) (tree : BaseTree bound),
      tree ∈ support (publicAdversary key.2) →
        FinalReads enough secrets tables key (instrument terminal key.2 tree)) :
    Pr{let roots ← secrets; let family ← Fintype.mPi publicAdversary;
       let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
         (OracleScript.compile terminal (HonestRequestGame.program enough terminal roots
           (fun publicKey => instrument terminal publicKey (family publicKey)) Requests.empty))}[
      BaseClassifierOffered.Accepted enough secrets terminal result] ≤
    Pr{let source ← $ᵗ (Input bound → Middle);
       let key ← (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).keygen (liftFull (source, terminal));
       let tree ← publicAdversary key.2}[
      HonestRequestSuffix.classified enough secrets (source, terminal) key tree Requests.empty (BaseClassifier.program enough) = true] := by
  have comparison :
      Pr{let roots ← secrets; let family ← Fintype.mPi publicAdversary;
         let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
           (OracleScript.compile terminal (HonestRequestGame.program enough terminal roots
             (fun publicKey => instrument terminal publicKey (family publicKey)) Requests.empty))}[
        BaseClassifierOffered.Accepted enough secrets terminal result] ≤
      Pr{let roots ← secrets; let family ← Fintype.mPi publicAdversary; let source ← $ᵗ (Input bound → Middle)}[
        HonestRequestSuffix.classified enough secrets (source, terminal) (HonestRequestGame.key enough (source, terminal) roots)
          (family (HonestRequestGame.key enough (source, terminal) roots).2) Requests.empty (BaseClassifier.program enough) = true] := by
    apply prEvent_bind_mono_of_support
    intro roots _
    apply prEvent_bind_mono_of_support
    intro family supported
    exact fixed_reverse enough secrets terminal roots family instrument erases
      (fun tables => reads tables (HonestRequestGame.key enough tables roots) _ (mem_support_mPi _ _ supported _))
  refine comparison.trans_eq ?_
  simpa only [prEvent_norm, bind_assoc, pure_bind] using
    (HonestRequestSuffix.raw_law enough secrets terminal publicAdversary Requests.empty
      (BaseClassifier.program enough)).prEvent_eq (fun result => result = true)

/-- Average over the original heterogeneous full-byte game, without any
conditioning on private alpha/beta or the generated public commitment pool. -/
theorem full_reverse (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (publicAdversary : ByteChainSecurity.FullAdversary bound 11) (instrument : Instrument bound)
    (erases : Erases enough secrets instrument)
    (reads : ∀ (terminal : Input bound → Terminal) (tables : FullTables bound)
      (key : ByteChainSecurity.Key) (tree : BaseTree bound), tree ∈ support (publicAdversary key.2) →
        FinalReads enough secrets tables key (instrument terminal key.2 tree)) :
    Pr{let terminal ← $ᵗ (Input bound → Terminal);
       let roots ← secrets; let family ← Fintype.mPi publicAdversary;
       let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
         (OracleScript.compile terminal (HonestRequestGame.program enough terminal roots
           (fun publicKey => instrument terminal publicKey (family publicKey)) Requests.empty))}[
      BaseClassifierOffered.Accepted enough secrets terminal result] ≤
    Pr{let tables ← @uniformSample (FullTables bound) (fullSampler bound);
       let key ← (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).keygen (liftFull tables);
       let tree ← publicAdversary key.2}[
      wins (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull tables) key tree] := by
  have comparison :
      Pr{let terminal ← $ᵗ (Input bound → Terminal);
         let roots ← secrets; let family ← Fintype.mPi publicAdversary;
         let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
           (OracleScript.compile terminal (HonestRequestGame.program enough terminal roots
             (fun publicKey => instrument terminal publicKey (family publicKey)) Requests.empty))}[
        BaseClassifierOffered.Accepted enough secrets terminal result] ≤
      Pr{let terminal ← $ᵗ (Input bound → Terminal); let source ← $ᵗ (Input bound → Middle);
         let key ← (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).keygen (liftFull (source, terminal));
         let tree ← publicAdversary key.2}[
        HonestRequestSuffix.classified enough secrets (source, terminal) key tree Requests.empty (BaseClassifier.program enough) = true] := by
    apply prEvent_bind_mono_of_support
    intro terminal _
    exact randomized_reverse enough secrets terminal publicAdversary instrument erases (reads terminal)
  refine comparison.trans_eq ?_
  have same := (HonestRequestSuffix.full_raw_law enough secrets publicAdversary Requests.empty
    (BaseClassifier.program enough)).prEvent_eq (fun result => result.2 = true)
  simpa only [prEvent_norm, bind_assoc, pure_bind, BaseClassifier.classified_wins] using same

/-- Only the genuinely public erased adversary receives the query budget.
No budget or failure bound is claimed for proof-service instrumentation. -/
theorem advantage_le (enough : 520 ≤ bound) (permutations : ProbComp (Equiv.Perm Generator.KeyMaterial.Cell))
    (publicAdversary : ByteChainSecurity.FullAdversary bound 11) (instrument : Instrument bound)
    (erases : Erases enough (KeySampling.idealSecrets permutations) instrument)
    (reads : ∀ (terminal : Input bound → Terminal) (tables : FullTables bound)
      (key : ByteChainSecurity.Key) (tree : BaseTree bound), tree ∈ support (publicAdversary key.2) →
        FinalReads enough (KeySampling.idealSecrets permutations) tables key (instrument terminal key.2 tree))
    (queries : Nat) (bounded : ∀ publicKey, ∀ tree ∈ support (publicAdversary publicKey), tree.Within queries) :
    Pr{let terminal ← $ᵗ (Input bound → Terminal);
       let roots ← KeySampling.idealSecrets permutations; let family ← Fintype.mPi publicAdversary;
       let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
         (OracleScript.compile terminal (HonestRequestGame.program enough terminal roots
           (fun publicKey => instrument terminal publicKey (family publicKey)) Requests.empty))}[
      BaseClassifierOffered.Accepted enough (KeySampling.idealSecrets permutations) terminal result] ≤
      ByteChainSecurity.securityBound queries :=
  (full_reverse enough (KeySampling.idealSecrets permutations) publicAdversary instrument erases reads).trans
    (ByteChainSecurity.full_advantage_le _ enough ChainAdapter.allowed permutations
      (fun _ => true) (by decide : 0 < 11) publicAdversary queries bounded)

section Descriptors
variable {Descriptor : Type}

/-- Public descriptions retain the originally sampled raw client and offer.
No inverse or canonical representative of the erased tree is selected. -/
theorem families_reverse (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (terminal : Input bound → Terminal) (roots : Fin 113 → Item)
    (original instrumented : HonestRequestGame.PublicKey → BaseTree bound)
    (erases : ∀ source : Input bound → Middle,
      let key := HonestRequestGame.key enough (source, terminal) roots
      run (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull (source, terminal)) key
        (instrumented key.2) Requests.empty =
      run (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull (source, terminal)) key
        (original key.2) Requests.empty)
    (reads : ∀ tables : FullTables bound, FinalReads enough secrets tables
      (HonestRequestGame.key enough tables roots) (instrumented (HonestRequestGame.key enough tables roots).2)) :
    Pr{let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
        (OracleScript.compile terminal (HonestRequestGame.program enough terminal roots instrumented Requests.empty))}[
      BaseClassifierOffered.Accepted enough secrets terminal result] ≤
    Pr{let source ← $ᵗ (Input bound → Middle)}[
      HonestRequestSuffix.classified enough secrets (source, terminal) (HonestRequestGame.key enough (source, terminal) roots)
        (original (HonestRequestGame.key enough (source, terminal) roots).2) Requests.empty (BaseClassifier.program enough) = true] := by
  have extended := BaseClassifierOffered.prefix_le_suffix enough secrets terminal roots instrumented reads
  have reverse := HonestRequestSuffix.reverse_event enough secrets terminal roots instrumented Requests.empty
    (BaseClassifier.program enough) (fun value => value = true)
  refine extended.trans (reverse.trans_eq ?_)
  apply prEvent_congr
  intro source
  simp only [BaseClassifier.classified_wins, wins, erases source]

/-- Marginalize the actual independently sampled descriptor family only
after static instrumentation has been erased. -/
theorem descriptor_raw_law (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (terminal : Input bound → Terminal) (descriptions : HonestRequestGame.PublicKey → ProbComp Descriptor)
    (original : HonestRequestGame.PublicKey → Descriptor → BaseTree bound) :
    (do let roots ← secrets; let family ← Fintype.mPi descriptions; let source ← $ᵗ (Input bound → Middle)
        let key := HonestRequestGame.key enough (source, terminal) roots
        pure (HonestRequestSuffix.classified enough secrets (source, terminal) key
          (original key.2 (family key.2)) Requests.empty (BaseClassifier.program enough))) =ᵈ
    (do let source ← $ᵗ (Input bound → Middle)
        let key ← (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).keygen (liftFull (source, terminal))
        let tree ← original key.2 <$> descriptions key.2
        pure (HonestRequestSuffix.classified enough secrets (source, terminal) key tree Requests.empty (BaseClassifier.program enough))) := by
  have marginal := EvalDistEq.bind_right (mx := secrets) (fun roots =>
    HonestRequestGame.family_selection descriptions ($ᵗ (Input bound → Middle))
      (fun source => (HonestRequestGame.key enough (source, terminal) roots).2)
      (fun source value => HonestRequestSuffix.classified enough secrets (source, terminal)
        (HonestRequestGame.key enough (source, terminal) roots)
        (original (HonestRequestGame.key enough (source, terminal) roots).2 value)
        Requests.empty (BaseClassifier.program enough)))
  refine marginal.trans ((EvalDistEq.bind_bind_swap _ _ _).trans ?_)
  apply EvalDistEq.bind_right
  intro source
  rw [HonestRequestGame.keygen]
  simp only [bind_map_left]
  exact .refl _

/-- The concrete descriptor form keeps the same raw client and selected
offer in the instrumented and bounded public experiments. -/
theorem descriptor_full_reverse (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (descriptions : HonestRequestGame.PublicKey → ProbComp Descriptor)
    (original : HonestRequestGame.PublicKey → Descriptor → BaseTree bound)
    (instrumented : (Input bound → Terminal) → HonestRequestGame.PublicKey → Descriptor → BaseTree bound)
    (erases : ∀ (tables : FullTables bound) (key : ByteChainSecurity.Key) (description : Descriptor),
      description ∈ support (descriptions key.2) →
      run (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull tables) key
        (instrumented tables.2 key.2 description) Requests.empty =
      run (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull tables) key
        (original key.2 description) Requests.empty)
    (reads : ∀ (terminal : Input bound → Terminal) (tables : FullTables bound)
      (key : ByteChainSecurity.Key) (description : Descriptor), description ∈ support (descriptions key.2) →
      FinalReads enough secrets tables key (instrumented terminal key.2 description)) :
    Pr{let terminal ← $ᵗ (Input bound → Terminal);
       let roots ← secrets; let family ← Fintype.mPi descriptions;
       let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
         (OracleScript.compile terminal (HonestRequestGame.program enough terminal roots
           (fun publicKey => instrumented terminal publicKey (family publicKey)) Requests.empty))}[
      BaseClassifierOffered.Accepted enough secrets terminal result] ≤
    Pr{let tables ← @uniformSample (FullTables bound) (fullSampler bound);
       let key ← (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).keygen (liftFull tables);
       let description ← descriptions key.2}[
      wins (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull tables) key (original key.2 description)] := by
  have comparison :
      Pr{let terminal ← $ᵗ (Input bound → Terminal);
         let roots ← secrets; let family ← Fintype.mPi descriptions;
         let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
           (OracleScript.compile terminal (HonestRequestGame.program enough terminal roots
             (fun publicKey => instrumented terminal publicKey (family publicKey)) Requests.empty))}[
        BaseClassifierOffered.Accepted enough secrets terminal result] ≤
      Pr{let terminal ← $ᵗ (Input bound → Terminal); let source ← $ᵗ (Input bound → Middle);
         let key ← (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).keygen (liftFull (source, terminal));
         let tree ← original key.2 <$> descriptions key.2}[
        HonestRequestSuffix.classified enough secrets (source, terminal) key tree Requests.empty (BaseClassifier.program enough) = true] := by
    apply prEvent_bind_mono_of_support
    intro terminal _
    have stage :
        Pr{let roots ← secrets; let family ← Fintype.mPi descriptions;
           let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
             (OracleScript.compile terminal (HonestRequestGame.program enough terminal roots
               (fun publicKey => instrumented terminal publicKey (family publicKey)) Requests.empty))}[
          BaseClassifierOffered.Accepted enough secrets terminal result] ≤
        Pr{let roots ← secrets; let family ← Fintype.mPi descriptions; let source ← $ᵗ (Input bound → Middle)}[
          HonestRequestSuffix.classified enough secrets (source, terminal) (HonestRequestGame.key enough (source, terminal) roots)
            (original (HonestRequestGame.key enough (source, terminal) roots).2
              (family (HonestRequestGame.key enough (source, terminal) roots).2)) Requests.empty (BaseClassifier.program enough) = true] := by
      apply prEvent_bind_mono_of_support
      intro roots _
      apply prEvent_bind_mono_of_support
      intro family supported
      exact families_reverse enough secrets terminal roots
        (fun publicKey => original publicKey (family publicKey))
        (fun publicKey => instrumented terminal publicKey (family publicKey))
        (fun source => erases (source, terminal) (HonestRequestGame.key enough (source, terminal) roots) _
          (mem_support_mPi _ _ supported _))
        (fun tables => reads terminal tables (HonestRequestGame.key enough tables roots) _
          (mem_support_mPi _ _ supported _))
    refine stage.trans_eq ?_
    simpa only [prEvent_norm, bind_assoc, pure_bind] using
      (descriptor_raw_law enough secrets terminal descriptions original).prEvent_eq (fun result => result = true)
  refine comparison.trans_eq ?_
  have same := (HonestRequestSuffix.full_raw_law enough secrets
    (fun publicKey => original publicKey <$> descriptions publicKey) Requests.empty
    (BaseClassifier.program enough)).prEvent_eq (fun result => result.2 = true)
  simpa only [prEvent_norm, bind_assoc, pure_bind, BaseClassifier.classified_wins, bind_map_left] using same

/-- The descriptor experiment inherits the original full-byte numeric
base bound at the erased public client's budget. -/
theorem descriptor_advantage_le (enough : 520 ≤ bound)
    (permutations : ProbComp (Equiv.Perm Generator.KeyMaterial.Cell))
    (descriptions : HonestRequestGame.PublicKey → ProbComp Descriptor)
    (original : HonestRequestGame.PublicKey → Descriptor → BaseTree bound)
    (instrumented : (Input bound → Terminal) → HonestRequestGame.PublicKey → Descriptor → BaseTree bound)
    (erases : ∀ (tables : FullTables bound) (key : ByteChainSecurity.Key) (description : Descriptor),
      description ∈ support (descriptions key.2) →
      run (fullScheme bound enough (PatchedWitnessDecoder.base (KeySampling.idealSecrets permutations))) (liftFull tables) key
        (instrumented tables.2 key.2 description) Requests.empty =
      run (fullScheme bound enough (PatchedWitnessDecoder.base (KeySampling.idealSecrets permutations))) (liftFull tables) key
        (original key.2 description) Requests.empty)
    (reads : ∀ (terminal : Input bound → Terminal) (tables : FullTables bound)
      (key : ByteChainSecurity.Key) (description : Descriptor), description ∈ support (descriptions key.2) →
      FinalReads enough (KeySampling.idealSecrets permutations) tables key (instrumented terminal key.2 description))
    (queries : Nat) (bounded : ∀ publicKey description, description ∈ support (descriptions publicKey) →
      (original publicKey description).Within queries) :
    Pr{let terminal ← $ᵗ (Input bound → Terminal);
       let roots ← KeySampling.idealSecrets permutations; let family ← Fintype.mPi descriptions;
       let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
         (OracleScript.compile terminal (HonestRequestGame.program enough terminal roots
           (fun publicKey => instrumented terminal publicKey (family publicKey)) Requests.empty))}[
      BaseClassifierOffered.Accepted enough (KeySampling.idealSecrets permutations) terminal result] ≤
      ByteChainSecurity.securityBound queries := by
  refine (descriptor_full_reverse enough (KeySampling.idealSecrets permutations)
    descriptions original instrumented erases reads).trans ?_
  have publicBound : ∀ publicKey, ∀ tree ∈ support (original publicKey <$> descriptions publicKey), tree.Within queries := by
    intro publicKey tree present
    simp only [support_map, Set.mem_image] at present
    obtain ⟨description, supported, rfl⟩ := present
    exact bounded publicKey description supported
  have compared := ByteChainSecurity.full_advantage_le bound enough ChainAdapter.allowed permutations
    (fun _ => true) (by decide : 0 < 11) (fun publicKey => original publicKey <$> descriptions publicKey) queries publicBound
  have aligned :
      Pr{let tables ← @uniformSample (FullTables bound) (fullSampler bound);
         let key ← (fullScheme bound enough (PatchedWitnessDecoder.base (KeySampling.idealSecrets permutations))).keygen (liftFull tables);
         let tree ← original key.2 <$> descriptions key.2}[
        wins (fullScheme bound enough (PatchedWitnessDecoder.base (KeySampling.idealSecrets permutations)))
          (liftFull tables) key tree] ≤ ByteChainSecurity.securityBound queries := compared
  simpa only [prEvent_norm, bind_map_left] using aligned

end Descriptors

end PQSBImprove.Security.InstrumentedBaseReverse

/- The actual secret-dependent hash-chain events under the faithful
heterogeneous ideal sampler. This file reuses pinned upstream deterministic
probe lemmas; the probability experiment has separate SHA256 and RIPEMD160
tables on all witness items of length at most 520. No concrete-hash or
unrestricted-query random-oracle identification is claimed. -/
import PQSBImprove.Security.HeterogeneousBounds
import PQSBImprove.Security.KeySampling

namespace PQSBImprove.Security.HeterogeneousForgery
open OracleComp OracleSpec TypedHashChain
open Introspection.Malleable Introspection.Malleable.CommitReveal
open scoped ENNReal

noncomputable local instance middleTableSampler : SampleableType (Item → Middle) :=
  instSampleableTypePiFintype
noncomputable local instance terminalTableSampler : SampleableType (Item → Terminal) :=
  instSampleableTypePiFintype

private theorem selected_law {T : Type} (left right : SampleableType T) :
    left.selectElem =ᵈ right.selectElem := by
  let : MeasurableSpace T := ⊤
  apply EvalDistEq.of_evalDist_eq
  simpa only [uniformSample] using
    SampleableType.evalDist_uniformSample_inst_irrel left right

/-- Uniform-sampler transport is done abstractly before specializing, so the
proof never needs to enumerate the finite heterogeneous table space. -/
theorem idealTables_law (sampler : SampleableType Tables) :
    idealTables =ᵈ (@uniformSample Tables sampler) := by
  change tableSampler.selectElem =ᵈ sampler.selectElem
  exact selected_law tableSampler sampler

private theorem pair_resample {A B C : Type} [Fintype A] [DecidableEq A]
    [SampleableType B] [SampleableType C]
    (input : A) (continuation : ((A → B) × (A → C)) → ProbComp Prop) :
    prEvent ($ᵗ ((A → B) × (A → C)) >>= continuation) =
      prEvent ($ᵗ B >>= fun value => $ᵗ ((A → B) × (A → C)) >>= fun tables =>
        continuation (Function.update tables.1 input value, tables.2)) := by
  simp only [SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind]
  exact prEvent_resample input
    (fun first : A → B => $ᵗ (A → C) >>= fun second => continuation (first, second))

/-- Resample only one SHA256 input; the RIPEMD160 table is preserved in full. -/
def updateRoot (tables : Tables) (input : Item) (value : Middle) : Tables :=
  (Function.update tables.1 input value, tables.2)

theorem root_resample (input : Item) (continuation : Tables → ProbComp Prop) :
    prEvent (idealTables >>= continuation) =
      prEvent ($ᵗ Middle >>= fun value => idealTables >>= fun tables =>
        continuation (updateRoot tables input value)) := by
  have law : idealTables =ᵈ ($ᵗ Tables) := idealTables_law inferInstance
  have before : prEvent (idealTables >>= continuation) =
      prEvent (($ᵗ Tables) >>= continuation) := by
    simpa only [id_map] using (law.bind_left continuation).prEvent_eq id
  have after : prEvent ($ᵗ Middle >>= fun value => ($ᵗ Tables) >>= fun tables =>
      continuation (updateRoot tables input value)) =
      prEvent ($ᵗ Middle >>= fun value => idealTables >>= fun tables =>
        continuation (updateRoot tables input value)) := by
    refine prEvent_bind_congr' ($ᵗ Middle)
      (fun value => ($ᵗ Tables) >>= fun tables => continuation (updateRoot tables input value))
      (fun value => idealTables >>= fun tables => continuation (updateRoot tables input value)) ?_
    intro value
    simpa only [id_map] using
      ((law.bind_left (fun tables => continuation (updateRoot tables input value))).prEvent_eq id).symm
  exact before.trans ((pair_resample (A := Item) (B := Middle) (C := Terminal) input continuation).trans after)

/-- The typed root update is exactly the deterministic upstream oracle update.
Its output retains the 32-byte embedding; no terminal output is changed. -/
theorem lift_updateRoot (tables : Tables) (input : Item) (value : Middle) :
    liftTable (updateRoot tables input value) =
      Function.update (liftTable tables) (.inl input) (embedMiddle value) := by
  funext query
  cases query with
  | inl item =>
    by_cases same : item = input
    · subst item
      simp [liftTable, updateRoot]
    · simp [liftTable, updateRoot, same]
  | inr pair => simp [liftTable, updateRoot]

/-- The pinned adversary tree is retained literally. Its oracle responses are
the width-checked embedded answers of the heterogeneous experiment. -/
abbrev ChainAdversary (N t : Nat) :=
  Introspection.Malleable.Adversary UpstreamInput Item (Fin N → Item)
    (HashChain.Sel N 1) (HashChain.Val Item Item) t

/-- The actual hidden-root event, including secret-dependent public keys and
honest responses, satisfies the upstream guessing reduction under the faithful
heterogeneous sampler. Only the SHA256 cell is redrawn. -/
theorem hitRoot_le {N t : Nat}
    (allowed : (Fin t → Option (HashChain.Sel N 1)) → Fin t → HashChain.Sel N 1 → Bool)
    (secretSampler : ProbComp (Fin N → Item)) (epsilon : ℝ≥0∞)
    (guessing : GuessBound secretSampler epsilon)
    (adversary : ChainAdversary N t) (queries : Nat)
    (bounded : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within queries)
    (index : Fin N) :
    Pr{let tables ← idealTables; let secrets ← secretSampler; let tree ← adversary (HashChain.commit (liftTable tables) secrets)}[
        Function.Injective secrets ∧
        HashChain.NotReqLe allowed (liftTable tables) secrets index 0 tree Requests.empty ∧
        HashChain.honestIn (liftTable tables) secrets index 0 ∈
          HashChain.trace allowed (liftTable tables) secrets tree Requests.empty] ≤
      ((queries + 1 : Nat) : ℝ≥0∞) * epsilon := by
  let guesses : (Fin N → Item) → ProbComp (List Item) := fun secrets => do
    let value ← $ᵗ Middle
    let tables ← idealTables
    let tree ← adversary (HashChain.simRootPk (liftTable tables) secrets index (embedMiddle value))
    return HashChain.simRootProbes allowed index (embedMiddle value) (liftTable tables)
      secrets tree Requests.empty
  have invariant : ∀ entry, entry = index ∨ entry ∈ (∅ : Finset (Fin N)) →
      ∀ secrets replacement, guesses (Function.update secrets entry replacement) = guesses secrets := by
    intro entry relevant secrets replacement
    rcases relevant with rfl | impossible
    · simp only [guesses, HashChain.simRootPk_update, HashChain.simRootProbes_update]
    · exact (Finset.notMem_empty entry impossible).elim
  have lengthBound : ∀ secrets, ∀ list ∈ support (guesses secrets), list.length ≤ queries + 1 := by
    intro secrets list present
    simp only [guesses, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at present
    obtain ⟨value, _, tables, _, tree, treePresent, rfl⟩ := present
    exact HashChain.simRootProbes_length allowed index (embedMiddle value) (liftTable tables)
      secrets tree Requests.empty queries (bounded _ tree treePresent)
  have guessed := guess_class_le secretSampler epsilon guessing index ∅ (Finset.notMem_empty index)
    guesses (queries + 1) invariant lengthBound
  simp only [Finset.card_empty, zero_add, pow_one, Finset.notMem_empty, false_implies,
    implies_true, true_and] at guessed
  refine le_trans ?_ guessed
  rw [prEvent_bind_bind_swap]
  refine prEvent_bind_mono secretSampler _ _ fun secrets _ => ?_
  by_cases distinct : Function.Injective secrets
  · rw [root_resample (secrets index)]
    simp only [guesses, prEvent_norm, lift_updateRoot]
    refine prEvent_bind_mono ($ᵗ Middle) _ _ fun value _ =>
      prEvent_bind_mono idealTables _ _ fun tables _ => ?_
    rw [HashChain.commit_update_root (liftTable tables) secrets index distinct (embedMiddle value)]
    refine prEvent_mono _ _ _ fun tree success => ?_
    exact HashChain.mem_simRootProbes allowed index (embedMiddle value) (liftTable tables)
      secrets distinct tree Requests.empty
      (fun position selection opening present => by simp [Requests.empty] at present)
      success.2.1 success.2.2
  · refine prEvent_bind_le _ _ fun tables _ => ?_
    refine le_trans (le_of_eq ?_) zero_le
    exact prEvent_eq_zero_of_forall_not _ _ fun tree success => distinct success.1

/-- The generated-key experiment needs no distinct-secret side condition in
the event: every supported key vector is already injective. The permutation
law is arbitrary, and the independent coordinate offsets give the exact
upstream conditional guessing bound used by the reduction. -/
theorem generated_hitRoot_le {t : Nat}
    (allowed : (Fin t → Option (HashChain.Sel 113 1)) → Fin t → HashChain.Sel 113 1 → Bool)
    (permutations : ProbComp (Equiv.Perm Generator.KeyMaterial.Cell))
    (adversary : ChainAdversary 113 t) (queries : Nat)
    (bounded : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within queries)
    (index : Fin 113) :
    Pr{let tables ← idealTables; let secrets ← KeySampling.idealSecrets permutations; let tree ← adversary (HashChain.commit (liftTable tables) secrets)}[
      HashChain.NotReqLe allowed (liftTable tables) secrets index 0 tree Requests.empty ∧
        HashChain.honestIn (liftTable tables) secrets index 0 ∈
          HashChain.trace allowed (liftTable tables) secrets tree Requests.empty] ≤
      ((queries + 1 : Nat) : ℝ≥0∞) * (Generator.KeyMaterial.spread : ℝ≥0∞)⁻¹ := by
  have result := hitRoot_le allowed (KeySampling.idealSecrets permutations) _
    (KeySampling.idealSecrets_guessBound permutations) adversary queries bounded index
  refine le_trans ?_ result
  refine prEvent_bind_mono idealTables _ _ fun tables _ => ?_
  refine prEvent_bind_mono (KeySampling.idealSecrets permutations) _ _ fun secrets present => ?_
  refine prEvent_mono (adversary (HashChain.commit (liftTable tables) secrets)) _ _
    fun tree success => ?_
  exact ⟨KeySampling.idealSecrets_injective permutations secrets present, success⟩

end PQSBImprove.Security.HeterogeneousForgery

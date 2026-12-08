/- Hidden-middle guessing in the faithful heterogeneous ideal experiment.
The two resampled values have different types and distributions. Candidate
RIPEMD inputs remain arbitrary bounded byte strings, not just 32-byte tags. -/
import PQSBImprove.Security.HeterogeneousForgery

namespace PQSBImprove.Security.HeterogeneousLink
open OracleComp OracleSpec TypedHashChain HeterogeneousForgery
open Introspection.Malleable Introspection.Malleable.CommitReveal
open scoped ENNReal

noncomputable local instance middleTableSampler : SampleableType (Item → Middle) :=
  instSampleableTypePiFintype
noncomputable local instance terminalTableSampler : SampleableType (Item → Terminal) :=
  instSampleableTypePiFintype

private theorem pair_resample_second {A B C : Type} [Fintype A] [DecidableEq A]
    [SampleableType B] [SampleableType C]
    (input : A) (continuation : ((A → B) × (A → C)) → ProbComp Prop) :
    prEvent ($ᵗ ((A → B) × (A → C)) >>= continuation) =
      prEvent ($ᵗ C >>= fun value => $ᵗ ((A → B) × (A → C)) >>= fun tables =>
        continuation (tables.1, Function.update tables.2 input value)) := by
  simp only [SampleableType.uniformSample_prod_eq_bind, bind_assoc, pure_bind]
  rw [prEvent_bind_bind_swap]
  rw [prEvent_resample input]
  refine prEvent_bind_congr' ($ᵗ C) _ _ fun value => ?_
  exact prEvent_bind_bind_swap _ _ _

/-- Only the selected RIPEMD160 cell is redrawn. -/
def updateTerminal (tables : Tables) (input : Item) (value : Terminal) : Tables :=
  (tables.1, Function.update tables.2 input value)

theorem terminal_resample (input : Item) (continuation : Tables → ProbComp Prop) :
    prEvent (idealTables >>= continuation) =
      prEvent ($ᵗ Terminal >>= fun value => idealTables >>= fun tables =>
        continuation (updateTerminal tables input value)) := by
  have law : idealTables =ᵈ ($ᵗ Tables) := idealTables_law inferInstance
  have before : prEvent (idealTables >>= continuation) =
      prEvent (($ᵗ Tables) >>= continuation) := by
    simpa only [id_map] using (law.bind_left continuation).prEvent_eq id
  have after : prEvent ($ᵗ Terminal >>= fun value => ($ᵗ Tables) >>= fun tables =>
      continuation (updateTerminal tables input value)) =
      prEvent ($ᵗ Terminal >>= fun value => idealTables >>= fun tables =>
        continuation (updateTerminal tables input value)) := by
    refine prEvent_bind_congr' ($ᵗ Terminal)
      (fun value => ($ᵗ Tables) >>= fun tables => continuation (updateTerminal tables input value))
      (fun value => idealTables >>= fun tables => continuation (updateTerminal tables input value)) ?_
    intro value
    simpa only [id_map] using
      ((law.bind_left (fun tables => continuation (updateTerminal tables input value))).prEvent_eq id).symm
  exact before.trans
    ((pair_resample_second (A := Item) (B := Middle) (C := Terminal) input continuation).trans after)

theorem lift_updateTerminal (tables : Tables) (input : Item) (value : Terminal) :
    liftTable (updateTerminal tables input value) =
      Function.update (liftTable tables) (.inr (0, input)) (embedTerminal value) := by
  funext query
  cases query with
  | inl item => simp [liftTable, updateTerminal]
  | inr pair =>
    obtain ⟨level, item⟩ := pair
    have zero : level = 0 := Subsingleton.elim _ _
    subst level
    by_cases same : item = input
    · subst item
      simp [liftTable, updateTerminal]
    · simp [liftTable, updateTerminal, same]

/-- The heterogeneous two-cell update is the pinned deterministic link oracle,
with SHA and RIPEMD values embedded at their actual distinct widths. -/
theorem lift_linkUpdate (tables : Tables) (input : Item) (middle : Middle) (terminal : Terminal) :
    liftTable (updateRoot (updateTerminal tables (embedMiddle middle) terminal) input middle) =
      HashChain.linkOracle (liftTable tables) (.inl input) 0
        (embedTerminal terminal) (embedMiddle middle) := by
  rw [lift_updateRoot, lift_updateTerminal]
  rfl

/-- An injectively embedded uniform value hits at most the given list length
over its own domain size. List entries need not lie in the embedding image. -/
theorem uniform_embedded_list {A B : Type} [SampleableType A]
    (embedding : A → B) (injective : Function.Injective embedding) (values : List B)
    (count : Nat) (lengthBound : values.length ≤ count) :
    Pr{let value ← $ᵗ A}[embedding value ∈ values] ≤
      (count : ℝ≥0∞) * (Nat.card A : ℝ≥0∞)⁻¹ := by
  calc Pr{let value ← $ᵗ A}[embedding value ∈ values]
      ≤ Pr{let value ← $ᵗ A}[∃ position : Fin count, values[position.val]? = some (embedding value)] := by
        refine prEvent_mono ($ᵗ A) _ _ fun value member => ?_
        obtain ⟨position, inRange, equal⟩ := List.mem_iff_getElem.mp member
        exact ⟨⟨position, lt_of_lt_of_le inRange lengthBound⟩, by simp [inRange, equal]⟩
    _ ≤ ∑ position : Fin count, Pr{let value ← $ᵗ A}[values[position.val]? = some (embedding value)] :=
      prEvent_exists_le _ _
    _ ≤ ∑ _position : Fin count, (Nat.card A : ℝ≥0∞)⁻¹ := by
      refine Finset.sum_le_sum fun position _ => ?_
      cases found : values[position.val]? with
      | none =>
        refine (le_of_eq ?_).trans zero_le
        exact prEvent_eq_zero_of_forall_not ($ᵗ A) _ fun value equal => by cases equal
      | some target =>
        have same : Pr{let value ← $ᵗ A}[some target = some (embedding value)] =
            Pr{let value ← $ᵗ A}[embedding value = target] :=
          prEvent_congr ($ᵗ A) _ _ fun _ => by simp [eq_comm]
        rw [same]
        exact SampleableType.prEvent_uniformSample_apply_eq_le injective target
    _ = (count : ℝ≥0∞) * (Nat.card A : ℝ≥0∞)⁻¹ := by simp

/-- The literal pinned hidden-link event, specialized only to chain depth one. -/
def LinkHit {N t : Nat}
    (allowed : (Fin t → Option (HashChain.Sel N 1)) → Fin t → HashChain.Sel N 1 → Bool)
    (secrets : Fin N → Item) (index : Fin N) (oracle : UpstreamTable)
    (tree : Tree UpstreamInput Item (HashChain.Sel N 1) (HashChain.Val Item Item) t) : Prop :=
  HashChain.ChainDistinct oracle secrets ∧
    HashChain.NotReqLe allowed oracle secrets index 1 tree Requests.empty ∧
    HashChain.honestIn oracle secrets index 0 ∉
      HashChain.queryList allowed oracle secrets tree Requests.empty ∧
    HashChain.honestIn oracle secrets index 1 ∈
      HashChain.trace allowed oracle secrets tree Requests.empty

/-- Naming a hidden middle value after arbitrary adaptive oracle queries is
bounded by its 256-bit space, despite a 160-bit terminal response. The event
uses the actual secret-dependent public key and honest component answers. -/
theorem hitLink_le {N t : Nat}
    (allowed : (Fin t → Option (HashChain.Sel N 1)) → Fin t → HashChain.Sel N 1 → Bool)
    (secrets : Fin N → Item) (distinct : Function.Injective secrets)
    (adversary : ChainAdversary N t) (queries : Nat)
    (bounded : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within queries)
    (index : Fin N) :
    Pr{let tables ← idealTables; let tree ← adversary (HashChain.commit (liftTable tables) secrets)}[
      LinkHit allowed secrets index (liftTable tables) tree] ≤
      ((queries + 1 : Nat) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  rw [root_resample (secrets index)]
  rw [prEvent_bind_congr' ($ᵗ Middle) _ _ fun middle =>
    terminal_resample (embedMiddle middle) _]
  rw [prEvent_bind_bind_swap]
  refine prEvent_bind_le ($ᵗ Terminal) _ fun terminal _ => ?_
  rw [prEvent_bind_bind_swap]
  refine prEvent_bind_le idealTables _ fun tables _ => ?_
  simp only [lift_linkUpdate]
  let baseOracle := liftTable tables
  let changed := fun middle : Middle => HashChain.linkOracle baseOracle
    (.inl (secrets index)) 0 (embedTerminal terminal) (embedMiddle middle)
  have compare :
      Pr{let middle ← $ᵗ Middle; let tree ← adversary (HashChain.commit (changed middle) secrets)}[
        LinkHit allowed secrets index (changed middle) tree] ≤
      Pr{let middle ← $ᵗ Middle; let tree ← adversary (HashChain.simLinkPk baseOracle secrets index 0 (embedTerminal terminal))}[
        embedMiddle middle ∈ HashChain.simLinkProbes allowed index 0
          (.inl (secrets index)) (embedTerminal terminal) baseOracle secrets tree Requests.empty] := by
    refine prEvent_bind_mono ($ᵗ Middle) _ _ fun middle _ => ?_
    by_cases chainDistinct : HashChain.ChainDistinct (changed middle) secrets
    · have commitment : HashChain.commit (changed middle) secrets =
          HashChain.simLinkPk baseOracle secrets index 0 (embedTerminal terminal) :=
        HashChain.linkOracle_commit distinct chainDistinct
      rw [commitment]
      refine prEvent_mono _ _ _ fun tree success => ?_
      have rootUnqueried : HashChain.honestIn baseOracle secrets index 0 ∉
          HashChain.queryList allowed (changed middle) secrets tree Requests.empty := by
        exact success.2.2.1
      have middleNamed : .inr (0, embedMiddle middle) ∈
          HashChain.trace allowed (changed middle) secrets tree Requests.empty := by
        have step : HashChain.honestIn (changed middle) secrets index 1 =
            .inr (0, embedMiddle middle) := by
          change (Sum.inr (0, (changed middle) (.inl (secrets index))) : UpstreamInput) = _
          simp only [changed, HashChain.linkOracle, Function.update_self]
        simpa only [step] using success.2.2.2
      exact HashChain.mem_simLinkProbes allowed index 0 (embedTerminal terminal) (embedMiddle middle)
        baseOracle secrets distinct chainDistinct tree Requests.empty
        (fun position selection opening present => by simp [Requests.empty] at present)
        success.2.1 rootUnqueried middleNamed
    · refine (le_of_eq ?_).trans zero_le
      exact prEvent_eq_zero_of_forall_not _ _ fun tree success => chainDistinct success.1
  refine compare.trans ?_
  rw [prEvent_bind_map_swap]
  refine prEvent_bind_le _ _ fun tree present => ?_
  have hit := uniform_embedded_list embedMiddle embedMiddle_injective
    (HashChain.simLinkProbes allowed index 0 (.inl (secrets index))
      (embedTerminal terminal) baseOracle secrets tree Requests.empty)
    (queries + 1)
    (HashChain.simLinkProbes_length allowed index 0 (.inl (secrets index))
      (embedTerminal terminal) baseOracle secrets tree Requests.empty queries (bounded _ tree present))
  have rhs : ((queries + 1 : Nat) : ℝ≥0∞) * (Nat.card Middle : ℝ≥0∞)⁻¹ =
      ((queries + 1 : Nat) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
    rw [Nat.card_eq_fintype_card, middle_card]
    norm_num
  exact hit.trans_eq rhs

/-- The generated secret sampler satisfies the fixed-key injectivity premise
on every supported vector. The event retains its chain-distinctness condition. -/
theorem generated_hitLink_le {t : Nat}
    (allowed : (Fin t → Option (HashChain.Sel 113 1)) → Fin t → HashChain.Sel 113 1 → Bool)
    (permutations : ProbComp (Equiv.Perm Generator.KeyMaterial.Cell))
    (adversary : ChainAdversary 113 t) (queries : Nat)
    (bounded : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within queries)
    (index : Fin 113) :
    Pr{let tables ← idealTables; let secrets ← KeySampling.idealSecrets permutations; let tree ← adversary (HashChain.commit (liftTable tables) secrets)}[
      LinkHit allowed secrets index (liftTable tables) tree] ≤
      ((queries + 1 : Nat) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  rw [prEvent_bind_bind_swap]
  refine prEvent_bind_le (KeySampling.idealSecrets permutations) _ fun secrets present => ?_
  exact hitLink_le allowed secrets (KeySampling.idealSecrets_injective permutations secrets present)
    adversary queries bounded index

end PQSBImprove.Security.HeterogeneousLink

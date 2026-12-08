/- Exact finite byte-domain partitions for the heterogeneous hash chain.
The length bound is arbitrary above the script-item limit; all cells outside
that limit remain present and retain their algorithm's output width. -/
import PQSBImprove.Security.OracleDomains

namespace PQSBImprove.Security.ByteOracleDomains
open OracleComp OracleSpec TypedHashChain Introspection.Malleable Introspection.Malleable.CommitReveal
open scoped ENNReal

abbrev Outside (bound : Nat) := {value : BoundedBytes bound // 520 < (bytes value).length}
abbrev FullTables (bound : Nat) :=
  (BoundedBytes bound → Middle) × (BoundedBytes bound → Terminal)
abbrev OutsideTables (bound : Nat) := (Outside bound → Middle) × (Outside bound → Terminal)
abbrev FullInput (bound : Nat) :=
  Introspection.Malleable.HashChain.In (BoundedBytes bound) (BoundedBytes bound) 1
abbrev OutsideInput (bound : Nat) :=
  Introspection.Malleable.HashChain.In (Outside bound) (Outside bound) 1

def widen {bound : Nat} (enough : 520 ≤ bound) (item : Item) : BoundedBytes bound :=
  ofBytes (bytes item) ((bytes_bound item).trans enough)

@[simp] theorem bytes_widen {bound : Nat} (enough : 520 ≤ bound) (item : Item) :
    bytes (widen enough item) = bytes item := rfl

/-- Every bounded byte string is either a script item or an outside cell.
Neither repeated prefixes nor length-zero encodings are identified. -/
def partition (bound : Nat) (enough : 520 ≤ bound) :
    BoundedBytes bound ≃ Item ⊕ Outside bound where
  toFun value := if small : (bytes value).length ≤ 520 then
    .inl (ofBytes (bytes value) small) else .inr ⟨value, by omega⟩
  invFun := Sum.elim (widen enough) Subtype.val
  left_inv value := by
    dsimp only
    split
    · apply bytes_injective bound
      rfl
    · rfl
  right_inv value := by
    cases value with
    | inl item =>
      dsimp only
      split
      · apply congrArg Sum.inl
        exact bytes_injective 520 rfl
      · rename_i small
        exact (small (bytes_bound item)).elim
    | inr outside =>
      dsimp only
      split
      · rename_i small
        exact (Nat.not_le.mpr outside.property small).elim
      · rfl

@[simp] theorem partition_widen (bound : Nat) (enough : 520 ≤ bound) (item : Item) :
    partition bound enough (widen enough item) = .inl item := by
  exact (partition bound enough).apply_symm_apply (.inl item)

@[simp] theorem partition_outside (bound : Nat) (enough : 520 ≤ bound)
    (outside : Outside bound) : partition bound enough outside.val = .inr outside := by
  exact (partition bound enough).apply_symm_apply (.inr outside)

/-- Splitting both algorithms gives four independent tables, not one common
output alphabet or a truncation of long queries. -/
def tableEquiv (bound : Nat) (enough : 520 ≤ bound) :
    FullTables bound ≃ Tables × OutsideTables bound where
  toFun full :=
    ((fun item => full.1 (widen enough item), fun item => full.2 (widen enough item)),
      (fun outside => full.1 outside.val, fun outside => full.2 outside.val))
  invFun split :=
    (fun value => Sum.elim split.1.1 split.2.1 (partition bound enough value),
      fun value => Sum.elim split.1.2 split.2.2 (partition bound enough value))
  left_inv full := by
    apply Prod.ext <;> funext value
    all_goals
      have reconstruction := (partition bound enough).symm_apply_apply value
      change Sum.elim (widen enough) Subtype.val (partition bound enough value) = value at reconstruction
      cases part : partition bound enough value with
      | inl item =>
        have same : widen enough item = value := by simpa only [part, Sum.elim_inl, Sum.elim_inr] using reconstruction
        simpa only [part, Sum.elim_inl] using congrArg _ same
      | inr outside =>
        have same : outside.val = value := by simpa only [part, Sum.elim_inl, Sum.elim_inr] using reconstruction
        simpa only [part, Sum.elim_inr] using congrArg _ same
  right_inv split := by
    rcases split with ⟨⟨first, second⟩, ⟨outsideFirst, outsideSecond⟩⟩
    simp only [partition_widen, partition_outside, Sum.elim_inl, Sum.elim_inr]

noncomputable abbrev fullSampler (bound : Nat) : SampleableType (FullTables bound) :=
  SampleableType.ofFintype (FullTables bound)
noncomputable abbrev outsideSampler (bound : Nat) : SampleableType (OutsideTables bound) :=
  SampleableType.ofFintype (OutsideTables bound)

private theorem equiv_product_law {A B C : Type} [SampleableType A]
    [SampleableType B] [SampleableType C] (equivalence : A ≃ B × C) :
    (do let value ← $ᵗ A; pure (equivalence value)) =ᵈ
      (do let first ← $ᵗ B; let second ← $ᵗ C; pure (first, second)) := by
  rw [bind_pure_comp]
  exact (SampleableType.map_uniformSample_evalDistEq_of_bijective equivalence.bijective).trans
    (SampleableType.evalDistEq_uniformSample_pair_of_bijective
      (f := Prod.mk (α := B) (β := C)) Function.bijective_id).symm

/-- An unrestricted finite byte table is exactly an independent product of
the script-item table and the outside table. The theorem is uniform in the
chosen maximum length and places no bound on the number of outside cells. -/
theorem full_table_law (bound : Nat) (enough : 520 ≤ bound) :
    (do let full ← @uniformSample (FullTables bound) (fullSampler bound)
        pure (tableEquiv bound enough full)) =ᵈ
      (do let inside ← @uniformSample Tables tableSampler
          let outside ← @uniformSample (OutsideTables bound) (outsideSampler bound)
          pure (inside, outside)) :=
  @equiv_product_law (FullTables bound) Tables (OutsideTables bound)
    (fullSampler bound) tableSampler (outsideSampler bound) (tableEquiv bound enough)

/-- Lift the outside answers into the same width-checked Item representation
used by the literal upstream hash-chain adversary. -/
def liftOutside {bound : Nat} (tables : OutsideTables bound) :
    OutsideInput bound → Item
  | .inl value => embedMiddle (tables.1 value)
  | .inr (_, value) => embedTerminal (tables.2 value)

def liftFull {bound : Nat} (tables : FullTables bound) : FullInput bound → Item
  | .inl value => embedMiddle (tables.1 value)
  | .inr (_, value) => embedTerminal (tables.2 value)

/-- This is a bijection of query labels for both algorithms. Every long byte
string remains queryable; the single chain-level label is also preserved. -/
def queryEquiv (bound : Nat) (enough : 520 ≤ bound) :
    FullInput bound ≃ UpstreamInput ⊕ OutsideInput bound where
  toFun
    | .inl value => (partition bound enough value).map Sum.inl Sum.inl
    | .inr (level, value) =>
      (partition bound enough value).map (fun item => .inr (level, item))
        (fun outside => .inr (level, outside))
  invFun
    | .inl (.inl item) => .inl (widen enough item)
    | .inl (.inr (level, item)) => .inr (level, widen enough item)
    | .inr (.inl outside) => .inl outside.val
    | .inr (.inr (level, outside)) => .inr (level, outside.val)
  left_inv query := by
    cases query with
    | inl value =>
      have reconstruction := (partition bound enough).symm_apply_apply value
      change Sum.elim (widen enough) Subtype.val (partition bound enough value) = value at reconstruction
      cases part : partition bound enough value <;>
        simpa only [part, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr] using
          congrArg Sum.inl reconstruction
    | inr pair =>
      rcases pair with ⟨level, value⟩
      have reconstruction := (partition bound enough).symm_apply_apply value
      change Sum.elim (widen enough) Subtype.val (partition bound enough value) = value at reconstruction
      cases part : partition bound enough value <;>
        simpa only [part, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr] using
          congrArg (fun item => Sum.inr (level, item)) reconstruction
  right_inv query := by
    rcases query with (item | ⟨level, item⟩) | (outside | ⟨level, outside⟩) <;>
      simp only [partition_widen, partition_outside, Sum.map_inl, Sum.map_inr]

/-- The label bijection preserves every width-checked oracle answer. -/
theorem full_oracle_eq (bound : Nat) (enough : 520 ≤ bound) (full : FullTables bound) :
    (fun query => liftFull full ((queryEquiv bound enough).symm query)) =
      Sum.elim (liftTable (tableEquiv bound enough full).1)
        (liftOutside (tableEquiv bound enough full).2) := by
  funext query
  rcases query with (item | ⟨level, item⟩) | (outside | ⟨level, outside⟩) <;> rfl

variable {K P N S : Type} {t : Nat}

/-- The honest hash-chain scheme still reads only script-item cells. The
adversary's interface contains every byte string up to the arbitrary bound. -/
def fullScheme (bound : Nat) (enough : 520 ≤ bound)
    (scheme : Scheme UpstreamInput Item K P N S t) :
    Scheme (FullInput bound) Item K P N S t :=
  OracleDomains.relabelScheme (queryEquiv bound enough) (OracleDomains.extend scheme)

theorem full_keygen (bound : Nat) (enough : 520 ≤ bound)
    (scheme : Scheme UpstreamInput Item K P N S t) (full : FullTables bound) :
    (fullScheme bound enough scheme).keygen (liftFull full) =
      scheme.keygen (liftTable (tableEquiv bound enough full).1) := by
  change scheme.keygen (fun query =>
    liftFull full ((queryEquiv bound enough).symm (.inl query))) = _
  congr 1
  funext query
  cases query <;> rfl

theorem full_wins (bound : Nat) (enough : 520 ≤ bound)
    (scheme : Scheme UpstreamInput Item K P N S t) (full : FullTables bound)
    (key : K) (tree : Tree (FullInput bound) Item N S t) :
    wins (fullScheme bound enough scheme) (liftFull full) key tree ↔
      wins (OracleDomains.extend scheme)
        (Sum.elim (liftTable (tableEquiv bound enough full).1)
          (liftOutside (tableEquiv bound enough full).2)) key
        (OracleDomains.relabelTree (queryEquiv bound enough) tree) := by
  rw [fullScheme, OracleDomains.wins_relabel, full_oracle_eq]

/-- Outside cells are one independent private table, sampled once and reused
through every adaptive continuation. They are not removed from the source game. -/
noncomputable def simulate (bound : Nat) (enough : 520 ≤ bound)
    (adversary : Adversary (FullInput bound) Item P N S t) :
    Adversary UpstreamInput Item P N S t :=
  OracleDomains.simulate
    (liftOutside <$> @uniformSample (OutsideTables bound) (outsideSampler bound))
    (OracleDomains.relabelAdversary (queryEquiv bound enough) adversary)

theorem simulate_within (bound : Nat) (enough : 520 ≤ bound)
    (adversary : Adversary (FullInput bound) Item P N S t) (queries : Nat)
    (bounded : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within queries) :
    ∀ publicKey, ∀ tree ∈ support (simulate bound enough adversary publicKey),
      tree.Within queries :=
  OracleDomains.simulate_within _ _ queries
    (OracleDomains.relabelAdversary_within _ adversary queries bounded)

/-- Exact full-byte game reduction, uniform in every finite maximum length.
The honest-domain sampler remains the heterogeneous SHA256/RIPEMD160 table;
the added inputs become private adversary randomness without a query penalty. -/
theorem full_advantage_eq (bound : Nat) (enough : 520 ≤ bound)
    (scheme : Scheme UpstreamInput Item K P N S t)
    (adversary : Adversary (FullInput bound) Item P N S t) :
    Pr{let full ← @uniformSample (FullTables bound) (fullSampler bound);
       let key ← (fullScheme bound enough scheme).keygen (liftFull full);
       let tree ← adversary (scheme.pk key)}[
      wins (fullScheme bound enough scheme) (liftFull full) key tree] =
    Pr{let inside ← @uniformSample Tables tableSampler;
       let key ← scheme.keygen (liftTable inside);
       let tree ← simulate bound enough adversary (scheme.pk key)}[
      wins scheme (liftTable inside) key tree] := by
  classical
  let renamed := OracleDomains.relabelAdversary (queryEquiv bound enough) adversary
  let game (pair : Tables × OutsideTables bound) : ProbComp Bool := do
    let key ← scheme.keygen (liftTable pair.1)
    let tree ← renamed (scheme.pk key)
    pure (decide (wins (OracleDomains.extend scheme)
      (Sum.elim (liftTable pair.1) (liftOutside pair.2)) key tree))
  have law := ((full_table_law bound enough).bind_left game).prEvent_eq (· = true)
  calc
    _ = Pr{let full ← @uniformSample (FullTables bound) (fullSampler bound);
           let result ← game (tableEquiv bound enough full)}[result = true] := by
      simp only [game, prEvent_norm, decide_eq_true_eq]
      apply prEvent_bind_congr' (@uniformSample (FullTables bound) (fullSampler bound))
      intro full
      rw [full_keygen]
      apply prEvent_bind_congr' (scheme.keygen (liftTable (tableEquiv bound enough full).1))
      intro key
      simp only [renamed, OracleDomains.relabelAdversary, prEvent_map]
      apply prEvent_congr
      intro tree
      exact full_wins bound enough scheme full key tree
    _ = Pr{let inside ← @uniformSample Tables tableSampler;
           let outside ← @uniformSample (OutsideTables bound) (outsideSampler bound);
           let result ← game (inside, outside)}[result = true] := by
      simpa only [bind_assoc, pure_bind, prEvent_norm] using law
    _ = _ := by
      simp only [game, prEvent_norm, decide_eq_true_eq]
      have product := OracleDomains.product_advantage_eq scheme
        (liftTable <$> @uniformSample Tables tableSampler)
        (liftOutside <$> @uniformSample (OutsideTables bound) (outsideSampler bound)) renamed
      simpa only [prEvent_norm, OracleDomains.extend, Sum.elim_inl, simulate, renamed] using product

/-- Any bound proved for all bounded honest-domain adversaries transfers to
the exact larger finite byte game. No probability bound is postulated here. -/
theorem full_advantage_le (bound : Nat) (enough : 520 ≤ bound)
    (scheme : Scheme UpstreamInput Item K P N S t) (queries : Nat) (securityBound : ℝ≥0∞)
    (secure : ∀ adversary : Adversary UpstreamInput Item P N S t,
      (∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within queries) →
      Pr{let inside ← @uniformSample Tables tableSampler;
         let key ← scheme.keygen (liftTable inside); let tree ← adversary (scheme.pk key)}[
        wins scheme (liftTable inside) key tree] ≤ securityBound)
    (adversary : Adversary (FullInput bound) Item P N S t)
    (bounded : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within queries) :
    Pr{let full ← @uniformSample (FullTables bound) (fullSampler bound);
       let key ← (fullScheme bound enough scheme).keygen (liftFull full);
       let tree ← adversary (scheme.pk key)}[
      wins (fullScheme bound enough scheme) (liftFull full) key tree] ≤ securityBound := by
  rw [full_advantage_eq]
  exact secure _ (simulate_within bound enough adversary queries bounded)

end PQSBImprove.Security.ByteOracleDomains

import Introspection.Script.Ideal
import Introspection.Script.Prob

/-! Step 1 of the proof of Theorem 2: fresh labels.

    The real game and the ideal game are coupled by exchanging the entries of the table at
    the signer's labels `(m, ρ_j)` with fresh challenges. The exchange is an involution of
    the pair (table, fresh challenges), so it preserves the uniform distribution. The two
    games agree unless a signing nonce equals the nonce of a label that the adversary
    queried, where the label of the successful round may be queried after the reply, or
    two rounds share a nonce. -/
namespace Introspection.Script
open OracleComp OracleSpec Malleable
open scoped ENNReal

variable {X V K P N S M R W G L α β : Type} {t T : Nat}

namespace Construction
variable (c : Construction X V K P N S t W G)

/-- The successful round is one of the rounds. -/
theorem rounds_mem (H : X → V) (k : K) (l : List (R × W)) (ρ : R) (g : G) (w : W)
    (h : c.rounds H k l = some (ρ, g, w)) : (ρ, w) ∈ l := by
  induction l with
  | nil => simp [rounds] at h
  | cons x xs ih =>
    obtain ⟨ρ', w'⟩ := x
    cases hs : c.search H k w' with
    | none => simp only [rounds, hs] at h; exact List.mem_cons_of_mem _ (ih h)
    | some g' =>
      simp only [rounds, hs, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _, rfl⟩ := h
      exact List.mem_cons_self

/-- Which round succeeds, and with which payload, depends on the challenges only. The
    nonces enter the outcome only through the nonce of the successful round. -/
theorem rounds_cases (H : X → V) (k : K) : ∀ {T : Nat} (ws : Fin T → W),
    (∀ ρs : Fin T → R, c.rounds H k (List.ofFn fun j => (ρs j, ws j)) = none) ∨
    ∃ j g, ∀ ρs : Fin T → R,
      c.rounds H k (List.ofFn fun j => (ρs j, ws j)) = some (ρs j, g, ws j) := by
  intro T
  induction T with
  | zero => intro ws; left; intro ρs; simp [rounds]
  | succ n ih =>
    intro ws
    cases hs : c.search H k (ws 0) with
    | some g =>
      right
      refine ⟨0, g, fun ρs => ?_⟩
      rw [List.ofFn_succ]
      simp only [rounds, hs]
    | none =>
      rcases ih (fun j => ws j.succ) with h | ⟨j, g, h⟩
      · left
        intro ρs
        rw [List.ofFn_succ]
        simp only [rounds, hs]
        exact h fun j => ρs j.succ
      · right
        refine ⟨j.succ, g, fun ρs => ?_⟩
        rw [List.ofFn_succ]
        simp only [rounds, hs]
        exact h fun j => ρs j.succ

theorem verify_congr (H : X → V) (chal chal' : M × R → W) (p : P) (m : M) (ρ : R) (g : G)
    (h : chal' (m, ρ) = chal (m, ρ)) : c.verify H chal' p m ρ g = c.verify H chal p m ρ g := by
  unfold verify
  rw [h]

variable [DecidableEq M] [DecidableEq R]

/-- The event of Step 1 in the ideal game with nonces `ρs` and fresh challenges `ws`: a
    label queried before the signing request has a signing nonce, or two rounds share a
    nonce, or a label queried after the reply has a signing nonce and is not the label of
    the successful round. -/
def bad (H : X → V) (chal : M × R → W) (k : K) (a : Tree X V M R W G) (ρs : Fin T → R)
    (ws : Fin T → W) : Prop :=
  match a.run H chal with
  | .output _ _ _ => False
  | .request m next =>
    (∃ l ∈ a.labels H chal, ∃ j, l = (m, ρs j)) ∨ ¬ Function.Injective ρs ∨
    let r := c.rounds H k (List.ofFn fun j => (ρs j, ws j))
    ∃ l ∈ (next (pub r)).labels H (patch chal m r),
      (∃ j, l = (m, ρs j)) ∧ ∀ ρ g w, r = some (ρ, g, w) → l ≠ (m, ρ)

end Construction

/-- The coupling of Step 1. When the nonces are distinct and the first phase of the
    adversary does not query a signer's label `(m, ρs j)`, exchange the table entries at
    these labels with the fresh challenges. Otherwise change nothing. -/
noncomputable def exchange (H : X → V) (a : Tree X V M R W G) (ρs : Fin T → R)
    (x : (M × R → W) × (Fin T → W)) : (M × R → W) × (Fin T → W) :=
  open Classical in
  match a.run H x.1 with
  | .output _ _ _ => x
  | .request m _ =>
    if Function.Injective ρs ∧ ∀ l ∈ a.labels H x.1, ∀ j, l ≠ (m, ρs j) then
      (Function.extend (fun j => (m, ρs j)) x.2 x.1, fun j => x.1 (m, ρs j))
    else x

theorem exchange_exchange (H : X → V) (a : Tree X V M R W G) (ρs : Fin T → R)
    (x : (M × R → W) × (Fin T → W)) : exchange H a ρs (exchange H a ρs x) = x := by
  classical
  obtain ⟨chal, ws⟩ := x
  cases hp : a.run H chal with
  | output m ρ g =>
    have e : exchange H a ρs (chal, ws) = (chal, ws) := by simp only [exchange, hp]
    rw [e, e]
  | request m next =>
    by_cases hg : Function.Injective ρs ∧ ∀ l ∈ a.labels H chal, ∀ j, l ≠ (m, ρs j)
    · have e : exchange H a ρs (chal, ws) =
          (Function.extend (fun j => (m, ρs j)) ws chal, fun j => chal (m, ρs j)) := by
        simp only [exchange, hp, ite_eq_left hg]
      set chal' := Function.extend (fun j => (m, ρs j)) ws chal with hchal'
      have hagree : ∀ l ∈ a.labels H chal, chal' l = chal l := fun l hl =>
        Function.extend_apply' _ _ _ (fun ⟨j, hj⟩ => hg.2 l hl j hj.symm)
      obtain ⟨hrun, hlab⟩ := Strategy.run_congr H chal chal' a hagree
      have hg' : Function.Injective ρs ∧ ∀ l ∈ a.labels H chal', ∀ j, l ≠ (m, ρs j) := by
        rw [hlab]; exact hg
      have e' : exchange H a ρs (chal', fun j => chal (m, ρs j)) =
          (Function.extend (fun j => (m, ρs j)) (fun j => chal (m, ρs j)) chal',
            fun j => chal' (m, ρs j)) := by
        simp only [exchange, hrun, hp, ite_eq_left hg']
      rw [e, e']
      have hinj : Function.Injective (fun j => (m, ρs j)) :=
        fun i j h => hg.1 (Prod.mk.inj h).2
      refine Prod.ext (funext fun l => ?_) (funext fun j => ?_)
      · dsimp only
        by_cases hl : ∃ j, (m, ρs j) = l
        · obtain ⟨j, rfl⟩ := hl
          exact hinj.extend_apply _ _ j
        · rw [Function.extend_apply' _ _ _ hl]
          exact Function.extend_apply' _ _ _ hl
      · exact hinj.extend_apply _ _ j
    · have e : exchange H a ρs (chal, ws) = (chal, ws) := by
        simp only [exchange, hp, ite_eq_right hg]
      rw [e, e]

theorem exchange_bijective (H : X → V) (a : Tree X V M R W G) (ρs : Fin T → R) :
    Function.Bijective (exchange (W := W) H a ρs) :=
  Function.Involutive.bijective (exchange_exchange H a ρs)

namespace Construction
variable (c : Construction X V K P N S t W G) [DecidableEq M] [DecidableEq R]

/-- The real game on the exchanged table is the ideal game, outside the event `bad`. -/
theorem wins_exchange (H : X → V) (k : K) (a : Tree X V M R W G) (ρs : Fin T → R)
    (chal : M × R → W) (ws : Fin T → W)
    (h : c.wins H (exchange H a ρs (chal, ws)).1 k ρs a) :
    c.idealWin H chal k a (c.rounds H k (List.ofFn fun j => (ρs j, ws j))) ∨
      c.bad H chal k a ρs ws := by
  classical
  cases hp : a.run H chal with
  | output m ρ g =>
    have e : exchange H a ρs (chal, ws) = (chal, ws) := by simp only [exchange, hp]
    rw [e] at h
    left
    unfold wins at h
    unfold idealWin
    simpa only [hp] using h
  | request m next =>
    by_cases hg : Function.Injective ρs ∧ ∀ l ∈ a.labels H chal, ∀ j, l ≠ (m, ρs j)
    · have e : exchange H a ρs (chal, ws) =
          (Function.extend (fun j => (m, ρs j)) ws chal, fun j => chal (m, ρs j)) := by
        simp only [exchange, hp, ite_eq_left hg]
      rw [e] at h
      set chal' := Function.extend (fun j => (m, ρs j)) ws chal with hchal'
      have hagree : ∀ l ∈ a.labels H chal, chal' l = chal l := fun l hl =>
        Function.extend_apply' _ _ _ (fun ⟨j, hj⟩ => hg.2 l hl j hj.symm)
      obtain ⟨hrun, -⟩ := Strategy.run_congr H chal chal' a hagree
      have hinj : Function.Injective (fun j => (m, ρs j)) :=
        fun i j h => hg.1 (Prod.mk.inj h).2
      have hat (j : Fin T) : chal' (m, ρs j) = ws j := hinj.extend_apply _ _ j
      have hout (l : M × R) (hl : ¬ ∃ j, (m, ρs j) = l) : chal' l = chal l :=
        Function.extend_apply' _ _ _ hl
      set r := c.rounds H k (List.ofFn fun j => (ρs j, ws j)) with hr
      have hsign : c.sign H chal' k m ρs = pub r := by
        unfold sign pub
        simp only [hat, hr]
      unfold wins at h
      simp only [hrun, hp, hsign] at h
      obtain ⟨hne, hv⟩ := h
      by_cases hb : ∃ l ∈ (next (pub r)).labels H (patch chal m r),
          (∃ j, l = (m, ρs j)) ∧ ∀ ρ g w, r = some (ρ, g, w) → l ≠ (m, ρ)
      · right
        unfold bad
        simp only [hp]
        exact Or.inr (Or.inr hb)
      · left
        have hpost : ∀ l ∈ (next (pub r)).labels H (patch chal m r),
            chal' l = patch chal m r l := by
          intro l hl
          by_cases hrange : ∃ j, (m, ρs j) = l
          · have hex : ∃ ρ g w, r = some (ρ, g, w) ∧ l = (m, ρ) := by
              by_contra hcon
              refine hb ⟨l, hl, ?_, fun ρ g w hrr hlm => hcon ⟨ρ, g, w, hrr, hlm⟩⟩
              obtain ⟨j, hj⟩ := hrange
              exact ⟨j, hj.symm⟩
            obtain ⟨ρ, g, w, hrr, rfl⟩ := hex
            have hmem := c.rounds_mem H k _ ρ g w hrr
            rw [List.mem_ofFn] at hmem
            obtain ⟨j, hj⟩ := hmem
            simp only [Prod.mk.injEq] at hj
            rw [hrr, ← hj.1, hat, hj.2]
            simp [patch, hj.1]
          · rw [hout l hrange]
            rcases hrr : r with _ | ⟨ρ, g, w⟩
            · rfl
            · have hmem := c.rounds_mem H k _ ρ g w (hr ▸ hrr)
              rw [List.mem_ofFn] at hmem
              obtain ⟨j, hj⟩ := hmem
              simp only [Prod.mk.injEq] at hj
              refine (Function.update_of_ne (fun e => hrange ⟨j, ?_⟩) _ _).symm
              rw [e, hj.1]
        obtain ⟨hrun', -⟩ := Strategy.run_congr H (patch chal m r) chal' _ hpost
        rw [hrun'] at hne hv
        unfold idealWin
        simp only [hp]
        refine ⟨hne, ?_⟩
        rw [← hv]
        refine c.verify_congr H _ _ _ _ _ _ ?_
        rw [patch_of_ne chal m r (_, _) hne]
        refine (hout _ fun ⟨j, hj⟩ => hne ?_).symm
        exact (congrArg Prod.fst hj).symm
    · right
      unfold bad
      simp only [hp]
      by_cases hinj : Function.Injective ρs
      · left
        by_contra hcon
        exact hg ⟨hinj, fun l hl j hlj => hcon ⟨l, hl, j, hlj⟩⟩
      · exact Or.inr (Or.inl hinj)

end Construction

section nonces
variable [Fintype R] [SampleableType R]

/-- Nonce `j` lies in a list that does not depend on it with probability at most the
    length of the list over the number of nonces. -/
theorem nonce_hit (j : Fin T) (F : (Fin T → R) → List R)
    (hF : ∀ ρs u, F (Function.update ρs j u) = F ρs) (q : Nat)
    (hq : ∀ ρs, (F ρs).length ≤ q) :
    Pr{let ρs ← $ᵗ (Fin T → R)}[ρs j ∈ F ρs] ≤ (q : ℝ≥0∞) / Fintype.card R := by
  refine prEvent_uniformTable_cell_le j _ _ fun ρs => ?_
  simp only [Function.update_self, hF]
  refine (SampleableType.prEvent_uniformSample_mem_le (F ρs)).trans ?_
  gcongr
  exact hq ρs

/-- Some nonce lies in a fixed list of length at most `q` with probability at most
    `T * q / |R|`. -/
theorem nonces_hit (Ls : List R) (q : Nat) (hq : Ls.length ≤ q) :
    Pr{let ρs ← $ᵗ (Fin T → R)}[∃ j, ρs j ∈ Ls] ≤ T * ((q : ℝ≥0∞) / Fintype.card R) := by
  have h := prEvent_exists_le_card_mul ($ᵗ (Fin T → R)) (fun j ρs => ρs j ∈ Ls)
    (fun j => nonce_hit j (fun _ => Ls) (fun _ _ => rfl) q fun _ => hq)
  simpa using h

/-- Two of `T` uniform nonces are equal with probability at most `T (T - 1) / 2 / |R|`. -/
theorem nonces_collide :
    Pr{let ρs ← $ᵗ (Fin T → R)}[¬ Function.Injective ρs] ≤
      ((T * (T - 1) / 2 : ℕ) : ℝ≥0∞) * ((1 : ℕ) / Fintype.card R) := by
  classical
  let pairs := (Finset.univ : Finset (Fin T)).powersetCard 2
  have hcard : pairs.card = T * (T - 1) / 2 := by
    simp [pairs, Finset.card_powersetCard, Nat.choose_two_right]
  rw [← hcard]
  refine le_trans (prEvent_mono _ _
    (fun ρs => ∃ s ∈ pairs, ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ρs i = ρs j) fun ρs h => ?_)
    (prEvent_exists_finset_le_card_mul pairs _ _ fun s hs => ?_)
  · simp only [Function.Injective, not_forall] at h
    obtain ⟨i, j, he, hne⟩ := h
    exact ⟨{i, j}, by simp [pairs, Finset.card_pair hne], i, by simp, j, by simp, hne, he⟩
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
    refine le_trans (prEvent_mono _ _ (fun ρs => ρs b ∈ [ρs a]) fun ρs h => ?_)
      (nonce_hit b (fun ρs => [ρs a]) (fun ρs u => by simp [Function.update_of_ne hab]) 1
        fun _ => by simp)
    obtain ⟨i, hi, j, hj, hne, he⟩ := h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hne
    · simp [he]
    · simp [he]
    · exact absurd rfl hne

end nonces

namespace Construction
variable (c : Construction X V K P N S t W G) [DecidableEq M] [DecidableEq R]
variable [Fintype R] [SampleableType R]

/-- For a fixed table and fixed fresh challenges, the event `bad` has probability at most
    `(Qc * T + T (T - 1) / 2) / |R|` over the nonces. -/
theorem bad_bound (H : X → V) (k : K) (a : Tree X V M R W G) (chal : M × R → W)
    (ws : Fin T → W) (Qc : Nat) (ha : a.Within Qc) :
    Pr{let ρs ← $ᵗ (Fin T → R)}[c.bad H chal k a ρs ws] ≤
      ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R := by
  classical
  cases hp : a.run H chal with
  | output m ρ g =>
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun ρs h => ?_) zero_le
    unfold bad at h
    simp only [hp] at h
  | request m next =>
    obtain ⟨q', hq, hleaf⟩ := Strategy.within_run Move.Within H chal a Qc ha
    rw [hp] at hleaf
    have hpostlen (r : Option (R × G)) (chal' : M × R → W) :
        ((next r).labels H chal').length ≤ q' := by
      obtain ⟨q'', hq'', -⟩ := Strategy.within_run _ H chal' (next r) q' (hleaf r)
      omega
    -- the three parts of the event
    let E₁ (ρs : Fin T → R) : Prop := ∃ j, ρs j ∈ (a.labels H chal).map Prod.snd
    let E₂ (ρs : Fin T → R) : Prop := ¬ Function.Injective ρs
    let E₃ (ρs : Fin T → R) : Prop :=
      let r := c.rounds H k (List.ofFn fun j => (ρs j, ws j))
      ∃ l ∈ (next (pub r)).labels H (patch chal m r),
        (∃ j, l = (m, ρs j)) ∧ ∀ ρ g w, r = some (ρ, g, w) → l ≠ (m, ρ)
    have h₁ : Pr{let ρs ← $ᵗ (Fin T → R)}[E₁ ρs] ≤
        T * (((a.labels H chal).length : ℕ) / Fintype.card R) :=
      nonces_hit _ _ (by simp)
    have h₂ : Pr{let ρs ← $ᵗ (Fin T → R)}[E₂ ρs] ≤
        ((T * (T - 1) / 2 : ℕ) : ℝ≥0∞) * ((1 : ℕ) / Fintype.card R) := nonces_collide
    have h₃ : Pr{let ρs ← $ᵗ (Fin T → R)}[E₃ ρs] ≤ T * ((q' : ℝ≥0∞) / Fintype.card R) := by
      rcases c.rounds_cases (R := R) H k ws with hnone | ⟨js, g, hsome⟩
      · refine le_trans (prEvent_mono _ _ (fun ρs => ∃ j, ρs j ∈
          ((next none).labels H chal).map Prod.snd) fun ρs h => ?_)
          (nonces_hit _ _ (by simpa using hpostlen none chal))
        simp only [E₃, hnone ρs, pub, patch, Option.map_none] at h
        obtain ⟨l, hl, ⟨j, rfl⟩, -⟩ := h
        exact ⟨j, List.mem_map.mpr ⟨_, hl, rfl⟩⟩
      · let F (ρs : Fin T → R) : List R :=
          ((next (some (ρs js, g))).labels H
            (Function.update chal (m, ρs js) (ws js))).map Prod.snd
        have hstep (j : Fin T) :
            Pr{let ρs ← $ᵗ (Fin T → R)}[j ≠ js ∧ ρs j ∈ F ρs] ≤
              (q' : ℝ≥0∞) / Fintype.card R := by
          by_cases hj : j = js
          · exact le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun ρs h => h.1 hj) zero_le
          · refine le_trans (prEvent_mono _ _ _ fun ρs h => h.2) (nonce_hit j F
              (fun ρs u => by simp only [F, Function.update_of_ne (Ne.symm hj)]) q'
              fun ρs => by simpa [F] using hpostlen _ _)
        refine le_trans (prEvent_mono _ _ (fun ρs => ∃ j, j ≠ js ∧ ρs j ∈ F ρs)
          fun ρs h => ?_) ?_
        · simp only [E₃, hsome ρs, pub, patch, Option.map_some] at h
          obtain ⟨l, hl, ⟨j, rfl⟩, hne⟩ := h
          refine ⟨j, fun e => hne _ _ _ rfl (by rw [e]), List.mem_map.mpr ⟨_, hl, rfl⟩⟩
        · simpa using prEvent_exists_le_card_mul ($ᵗ (Fin T → R))
            (fun j ρs => j ≠ js ∧ ρs j ∈ F ρs) hstep
    calc
      _ ≤ Pr{let ρs ← $ᵗ (Fin T → R)}[(E₁ ρs ∨ E₂ ρs) ∨ E₃ ρs] := by
        refine prEvent_mono _ _ _ fun ρs h => ?_
        unfold bad at h
        simp only [hp] at h
        rcases h with ⟨l, hl, j, rfl⟩ | h | h
        · exact Or.inl (Or.inl ⟨j, List.mem_map.mpr ⟨_, hl, rfl⟩⟩)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      _ ≤ T * (((a.labels H chal).length : ℕ) / Fintype.card R) +
          ((T * (T - 1) / 2 : ℕ) : ℝ≥0∞) * ((1 : ℕ) / Fintype.card R) +
          T * ((q' : ℝ≥0∞) / Fintype.card R) :=
        (prEvent_or_le _ _ _).trans (add_le_add ((prEvent_or_le _ _ _).trans
          (add_le_add h₁ h₂)) h₃)
      _ = _ := by
        rw [← hq]
        simp only [div_eq_mul_inv]
        push_cast
        ring

/-- Step 1. For a fixed oracle `H`, key and adversary tree with at most `Qc` queries to
    `chal`, the real game is won with probability at most that of the ideal game, in which
    round `j` uses the fresh challenge `ws j`, plus `(Qc * T + T (T - 1) / 2) / |R|`. -/
theorem step1 [Fintype M] [SampleableType W] (H : X → V) (k : K) (a : Tree X V M R W G)
    (T Qc : Nat) (ha : a.Within Qc) :
    Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R)}[c.wins H chal k ρs a] ≤
      Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R); let ws ← $ᵗ (Fin T → W)}[
        c.idealWin H chal k a (c.rounds H k (List.ofFn fun j => (ρs j, ws j)))] +
      ((Qc * T + T * (T - 1) / 2 : ℕ) : ℝ≥0∞) / Fintype.card R := by
  calc
    _ = Pr{let ρs ← $ᵗ (Fin T → R); let chal ← $ᵗ (M × R → W)}[c.wins H chal k ρs a] :=
      pr_swap _ _ _
    _ = Pr{let ρs ← $ᵗ (Fin T → R); let chal ← $ᵗ (M × R → W); let ws ← $ᵗ (Fin T → W)}[
          c.wins H (exchange H a ρs (chal, ws)).1 k ρs a] := by
      refine prEvent_bind_congr' _ _ _ fun ρs => ?_
      have hb : Function.Bijective (Function.uncurry fun (chal : M × R → W)
          (ws : Fin T → W) => exchange H a ρs (chal, ws)) := exchange_bijective H a ρs
      rw [← SampleableType.prEvent_uniformSample_fst (β := Fin T → W)
        (fun chal => c.wins H chal k ρs a)]
      exact (SampleableType.prEvent_uniformSample_pair_of_bijective hb
        (fun z => c.wins H z.1 k ρs a)).symm
    _ ≤ Pr{let ρs ← $ᵗ (Fin T → R); let chal ← $ᵗ (M × R → W); let ws ← $ᵗ (Fin T → W)}[
          c.idealWin H chal k a (c.rounds H k (List.ofFn fun j => (ρs j, ws j))) ∨
            c.bad H chal k a ρs ws] :=
      prEvent_bind_mono' _ _ _ fun ρs _ => prEvent_bind_mono' _ _ _ fun chal _ =>
        prEvent_mono _ _ _ fun ws h => c.wins_exchange H k a ρs chal ws h
    _ ≤ Pr{let ρs ← $ᵗ (Fin T → R); let chal ← $ᵗ (M × R → W); let ws ← $ᵗ (Fin T → W)}[
          c.idealWin H chal k a (c.rounds H k (List.ofFn fun j => (ρs j, ws j)))] +
        Pr{let ρs ← $ᵗ (Fin T → R); let chal ← $ᵗ (M × R → W); let ws ← $ᵗ (Fin T → W)}[
          c.bad H chal k a ρs ws] := by
      have h := prEvent_or_le
        (do
          let ρs ← $ᵗ (Fin T → R)
          let chal ← $ᵗ (M × R → W)
          let ws ← $ᵗ (Fin T → W)
          pure (ρs, chal, ws) : ProbComp _)
        (fun z => c.idealWin H z.2.1 k a (c.rounds H k (List.ofFn fun j => (z.1 j, z.2.2 j))))
        (fun z => c.bad H z.2.1 k a z.1 z.2.2)
      simpa only [prEvent_norm] using h
    _ = Pr{let chal ← $ᵗ (M × R → W); let ρs ← $ᵗ (Fin T → R); let ws ← $ᵗ (Fin T → W)}[
          c.idealWin H chal k a (c.rounds H k (List.ofFn fun j => (ρs j, ws j)))] +
        Pr{let chal ← $ᵗ (M × R → W); let ws ← $ᵗ (Fin T → W); let ρs ← $ᵗ (Fin T → R)}[
          c.bad H chal k a ρs ws] := by
      rw [pr_swap_first, pr_rotate ($ᵗ (Fin T → R)) ($ᵗ (M × R → W)) ($ᵗ (Fin T → W))
        fun ρs chal ws => c.bad H chal k a ρs ws]
    _ ≤ _ := by
      gcongr
      exact prEvent_bind_le' _ _ _ fun chal _ => prEvent_bind_le' _ _ _ fun ws _ =>
        c.bad_bound H k a chal ws Qc ha

end Construction
end Introspection.Script

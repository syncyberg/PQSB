import Introspection.Script.Basic

/-! The signer of `Construction.sign`, described by indices: the reply is `(ρs j, g)` for
    the first round `j` whose search returns a payload `g`, and `none` if every round
    fails. These lemmas document the definition; the proof of Theorem 2 does not use
    them. -/
namespace Introspection.Script

variable {X V K P N S M R W G : Type} {t : Nat}

namespace Construction
variable (c : Construction X V K P N S t W G)

theorem rounds_ofFn_eq_none_iff (H : X → V) (k : K) : ∀ {T : Nat} (rs : Fin T → R × W),
    c.rounds H k (List.ofFn rs) = none ↔ ∀ j, c.search H k (rs j).2 = none := by
  intro T
  induction T with
  | zero => intro rs; simp [rounds]
  | succ n ih =>
    intro rs
    rw [List.ofFn_succ]
    have e : rs 0 = ((rs 0).1, (rs 0).2) := rfl
    rw [e]
    cases hs : c.search H k (rs 0).2 with
    | some g =>
      simp only [rounds, hs]
      refine ⟨fun h => by simp at h, fun h => ?_⟩
      rw [h 0] at hs
      simp at hs
    | none =>
      simp only [rounds, hs]
      rw [ih]
      refine ⟨fun h j => ?_, fun h j => h j.succ⟩
      refine Fin.cases ?_ (fun i => ?_) j
      · exact hs
      · exact h i

theorem rounds_ofFn_eq_some_iff (H : X → V) (k : K) : ∀ {T : Nat} (rs : Fin T → R × W)
    (ρ : R) (g : G) (w : W),
    c.rounds H k (List.ofFn rs) = some (ρ, g, w) ↔
      ∃ j, rs j = (ρ, w) ∧ c.search H k w = some g ∧
        ∀ i, i < j → c.search H k (rs i).2 = none := by
  intro T
  induction T with
  | zero => intro rs ρ g w; simp [rounds]
  | succ n ih =>
    intro rs ρ g w
    rw [List.ofFn_succ]
    have e : rs 0 = ((rs 0).1, (rs 0).2) := rfl
    rw [e]
    cases hs : c.search H k (rs 0).2 with
    | some g₀ =>
      simp only [rounds, hs, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨0, Prod.ext h1 h3, ?_, fun i hi => absurd hi (Fin.not_lt_zero i)⟩
        rw [← h3, hs, h2]
      · rintro ⟨j, hj, hg, hmin⟩
        by_cases hj0 : j = 0
        · subst hj0
          have h1 : (rs 0).1 = ρ := congrArg Prod.fst hj
          have h3 : (rs 0).2 = w := congrArg Prod.snd hj
          refine ⟨h1, ?_, h3⟩
          rw [h3, hg] at hs
          exact (Option.some.inj hs).symm
        · have := hmin 0 (Fin.pos_of_ne_zero hj0)
          rw [this] at hs
          simp at hs
    | none =>
      simp only [rounds, hs]
      rw [ih]
      constructor
      · rintro ⟨j, hj, hg, hmin⟩
        refine ⟨j.succ, hj, hg, fun i hi => ?_⟩
        revert hi
        refine Fin.cases (fun _ => hs) (fun i' hi' => ?_) i
        exact hmin i' (Fin.succ_lt_succ_iff.mp hi')
      · rintro ⟨j, hj, hg, hmin⟩
        revert hj hmin
        refine Fin.cases (fun hj _ => ?_) (fun j' hj hmin => ?_) j
        · have h3 : (rs 0).2 = w := congrArg Prod.snd hj
          rw [h3, hg] at hs
          simp at hs
        · exact ⟨j', hj, hg, fun i hi => hmin i.succ (Fin.succ_lt_succ_iff.mpr hi)⟩

/-- The signer replies with `(ρ, g)` exactly when some round `j` has the nonce `ρ`, its
    search returns `g`, and the search fails in every earlier round. -/
theorem sign_eq_some_iff {T : Nat} (H : X → V) (chal : M × R → W) (k : K) (m : M)
    (ρs : Fin T → R) (ρ : R) (g : G) :
    c.sign H chal k m ρs = some (ρ, g) ↔
      ∃ j, ρs j = ρ ∧ c.search H k (chal (m, ρs j)) = some g ∧
        ∀ i, i < j → c.search H k (chal (m, ρs i)) = none := by
  unfold sign
  constructor
  · intro h
    obtain ⟨⟨ρ', g', w⟩, hr, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨j, hj, hg, hmin⟩ := (c.rounds_ofFn_eq_some_iff H k _ _ _ _).mp hr
    simp only [Prod.mk.injEq] at hj
    obtain ⟨rfl, rfl⟩ := hj
    exact ⟨j, rfl, hg, hmin⟩
  · rintro ⟨j, rfl, hg, hmin⟩
    have := (c.rounds_ofFn_eq_some_iff H k (fun j => (ρs j, chal (m, ρs j))) (ρs j) g
      (chal (m, ρs j))).mpr ⟨j, rfl, hg, hmin⟩
    rw [this]
    rfl

/-- The signer gives up exactly when the search fails in every round. -/
theorem sign_eq_none_iff {T : Nat} (H : X → V) (chal : M × R → W) (k : K) (m : M)
    (ρs : Fin T → R) :
    c.sign H chal k m ρs = none ↔ ∀ j, c.search H k (chal (m, ρs j)) = none := by
  unfold sign
  rw [Option.map_eq_none_iff]
  exact c.rounds_ofFn_eq_none_iff H k _

end Construction
end Introspection.Script

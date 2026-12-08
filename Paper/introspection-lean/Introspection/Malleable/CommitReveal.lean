import Introspection.Malleable.Basic
import Introspection.Malleable.Guess

/-! Proposition 1 of the paper (`prop:hash`): the commit-and-reveal signature, with plain commitments.

    The public key is a list of `E` commitments `C e = H (x e)` to secrets
    `x e`, where `H : X → V` is a random oracle. A signature component opens
    one entry by revealing its secret. `scheme` is this construction as a
    `Malleable.Scheme`. Let `ε` bound the guessing probability of each secret
    given the others. For every adversary with at most `Q` oracle queries in
    the game of Definition 4,

      `advantage ≤ (Q+1)·E·(1/|V| + ε·(1+ε)^(E-1))`    (`advantage_le`),
      `advantage ≤ (Q+1)·E·(1/|V| + ε)`                 (`advantage_le_of_injective`)

    where the second bound is for secrets that are always distinct. Further
    forms: `advantage_le_add_collision` and `advantage_le_add_choose` add the
    probability of equal secrets as a separate term, and
    `advantage_le_second_order` and `advantage_le_paper` simplify the factor.

    Proof. A winning output contains an opening that is not among the replies.
    `probe` is the first such opening. It hashes to a commitment.
    * If it is not a secret, it is another preimage of a commitment. Each of
      the `Q` queries and the output hits one of the `E` commitments with
      probability `1/|V|` (`preimage_le`).
    * If it is the secret `v` of some entries, none of them was opened. Let
      `T` be the set of these entries. Redraw the oracle at `v`. The run does
      not depend on the secrets of `T` until it first queries or outputs `v`,
      so each of its `Q+1` candidates is the common secret of `T` with
      probability at most `ε^|T|` (`class_hit_le`). Summing over `T` gives
      `(Q+1)·E·ε·(1+ε)^(E-1)`.

    The factor `(1+ε)^(E-1)` cannot be dropped by this argument. The
    commitments show which secrets coincide, so the view of the adversary is
    not independent of a secret that equals another unopened one. -/
namespace Introspection.Malleable.CommitReveal
open OracleComp OracleSpec
open scoped ENNReal

variable {X V : Type} {E t : ℕ}

/-! ## The scheme -/

/-- The opening `y` is one of the replies recorded in the answered requests `τ`. -/
def Opened (τ : Requests (Fin E) X t) (y : X) : Prop := ∃ i, (τ i).map Prod.snd = some y

instance [DecidableEq X] (τ : Requests (Fin E) X t) (y : X) : Decidable (Opened τ y) :=
  inferInstanceAs (Decidable (∃ i, (τ i).map Prod.snd = some y))

theorem Opened.mono {τ τ' : Requests (Fin E) X t} (h : τ.le τ') {y : X} (hy : Opened τ y) :
    Opened τ' y := by
  obtain ⟨i, hi⟩ := hy
  cases hτ : τ i with
  | none => simp [hτ] at hi
  | some z => exact ⟨i, by rw [h i z hτ]; simpa [hτ] using hi⟩

/-- The commit-and-reveal signature as a malleable multi-time signature (HORS without its
    digest). The oracle is `H : X → V`. The key consists of the secrets
    `x : Fin E → X`, drawn from `secrets`, and their commitments `H (x e)`;
    the public key is the commitments. A selection is an entry index and its
    signature component is the secret of that entry. `allowed` says which
    requests the signer answers and `adm` which tuples of selections are
    admissible; neither is constrained. `verify` accepts an admissible tuple
    whose openings hash to the selected commitments. The variants of `τ` are
    the valid pairs all of whose openings are among the replies in `τ`. -/
def scheme [DecidableEq V] (secrets : ProbComp (Fin E → X))
    (allowed : (Fin t → Option (Fin E)) → Fin t → Fin E → Bool)
    (adm : (Fin t → Fin E) → Bool) (ht : 0 < t) :
    Scheme X V ((Fin E → X) × (Fin E → V)) (Fin E → V) (Fin E) X t where
  keygen H := do
    let x ← secrets
    return (x, fun e => H (x e))
  pk k := k.2
  sign _ k _ n := k.1 n
  allowed := allowed
  verify H p n s := adm n && decide (∀ i, H (s i) = p (n i))
  mall H p τ := {z | (adm z.1 && decide (∀ i, H (z.2 i) = p (z.1 i))) = true ∧
    ∀ i, Opened τ (z.2 i)}
  mall_mono := by
    intro H p τ τ' h z hz
    exact ⟨hz.1, fun i => (hz.2 i).mono h⟩
  mall_empty := by
    intro H p
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_forall]
    intro _
    exact ⟨⟨0, ht⟩, fun ⟨i, hi⟩ => by simp [Requests.empty] at hi⟩
  mall_self := by
    intro H k n hv
    exact ⟨hv, fun i => ⟨i, rfl⟩⟩

theorem opened_iff {τ : Requests (Fin E) X t} {y : X} :
    Opened τ y ↔ ∃ i n, τ i = some (n, y) := by
  constructor
  · rintro ⟨i, hi⟩
    cases hτ : τ i with
    | none => simp [hτ] at hi
    | some z =>
      obtain ⟨n, y'⟩ := z
      refine ⟨i, n, ?_⟩
      simp only [hτ, Option.map_some, Option.some.injEq] at hi
      rw [hτ, hi]
  · rintro ⟨i, n, hi⟩
    exact ⟨i, by rw [hi]; rfl⟩

section spec
variable [DecidableEq V] (secrets : ProbComp (Fin E → X))
  (allowed : (Fin t → Option (Fin E)) → Fin t → Fin E → Bool)
  (adm : (Fin t → Fin E) → Bool) (ht : 0 < t)

/-- Key generation draws the secrets and commits to each with the oracle. -/
theorem keygen_eq (H : X → V) : (scheme secrets allowed adm ht).keygen H =
    (do let x ← secrets; return (x, fun e => H (x e))) := rfl

/-- The public key is the list of commitments. -/
theorem pk_eq (k : (Fin E → X) × (Fin E → V)) : (scheme secrets allowed adm ht).pk k = k.2 := rfl

/-- The signature component for the entry `n` is its secret. -/
theorem sign_eq (H : X → V) (k : (Fin E → X) × (Fin E → V)) (i : Fin t) (n : Fin E) :
    (scheme secrets allowed adm ht).sign H k i n = k.1 n := rfl

/-- Verification accepts exactly the admissible tuples whose openings hash to
    the selected commitments. -/
theorem verify_iff (H : X → V) (p : Fin E → V) (n : Fin t → Fin E) (s : Fin t → X) :
    (scheme secrets allowed adm ht).verify H p n s = true ↔
      adm n = true ∧ ∀ i, H (s i) = p (n i) := by
  simp [scheme]

/-- The variants of `τ` are the valid pairs all of whose openings are replies in `τ`. -/
theorem mem_mall_iff (H : X → V) (p : Fin E → V) (τ : Requests (Fin E) X t)
    (n : Fin t → Fin E) (s : Fin t → X) :
    (n, s) ∈ (scheme secrets allowed adm ht).mall H p τ ↔
      (scheme secrets allowed adm ht).verify H p n s = true ∧
        ∀ i, ∃ j m, τ j = some (m, s i) := by
  simp only [← opened_iff]
  rfl

/-- With distinct commitments a set of answered requests has at most `t ^ t`
    variants: every opening of a variant is one of at most `t` replies, and
    the opening determines the entry. For a public key with repeated
    commitments the same opening is valid for several entries, so this count
    does not hold for every `p`. -/
theorem mall_encard_le_of_injective (H : X → V) (p : Fin E → V) (hp : Function.Injective p)
    (τ : Requests (Fin E) X t) :
    ((scheme secrets allowed adm ht).mall H p τ).encard ≤ ((t ^ t : ℕ) : ℕ∞) := by
  classical
  let f : (Fin t → Fin E) × (Fin t → X) → (Fin t → Fin t) := fun z i =>
    if h : Opened τ (z.2 i) then h.choose else ⟨0, ht⟩
  have hf : ∀ z ∈ (scheme secrets allowed adm ht).mall H p τ, ∀ i,
      (τ (f z i)).map Prod.snd = some (z.2 i) := by
    intro z hz i
    have h : Opened τ (z.2 i) := hz.2 i
    simp only [f, h, ↓reduceDIte]
    exact h.choose_spec
  have hinj : Set.InjOn f ((scheme secrets allowed adm ht).mall H p τ) := by
    intro z hz z' hz' hff
    have hs : z.2 = z'.2 := by
      funext i
      have e1 := hf z hz i
      rw [hff] at e1
      exact Option.some.inj (e1.symm.trans (hf z' hz' i))
    have hn : z.1 = z'.1 := by
      funext i
      have v1 := ((verify_iff secrets allowed adm ht H p z.1 z.2).mp hz.1).2 i
      have v2 := ((verify_iff secrets allowed adm ht H p z'.1 z'.2).mp hz'.1).2 i
      exact hp (by rw [← v1, ← v2, hs])
    exact Prod.ext hn hs
  calc ((scheme secrets allowed adm ht).mall H p τ).encard
      = (f '' (scheme secrets allowed adm ht).mall H p τ).encard := hinj.encard_image.symm
    _ ≤ ENat.card (Fin t → Fin t) := Set.encard_le_card
    _ = ((t ^ t : ℕ) : ℕ∞) := by simp [ENat.card_eq_coe_fintype_card]

end spec

section defs
variable [DecidableEq X]

/-- The first opening of the output `s` that is not among the replies in `τ`. -/
def target (s : Fin t → X) (τ : Requests (Fin E) X t) : Option X :=
  (List.ofFn s).find? (fun y => decide (¬ Opened τ y))

theorem target_spec {s : Fin t → X} {τ : Requests (Fin E) X t} {y : X}
    (h : target s τ = some y) : ¬ Opened τ y ∧ ∃ i, s i = y := by
  have h1 := List.find?_some h
  have h2 := List.mem_of_find?_eq_some h
  exact ⟨by simpa using h1, by simpa [List.mem_ofFn] using h2⟩

theorem target_exists {s : Fin t → X} {τ : Requests (Fin E) X t}
    (h : ∃ i, ¬ Opened τ (s i)) : ∃ y, target s τ = some y := by
  obtain ⟨i, hi⟩ := h
  cases hh : target s τ with
  | some y => exact ⟨y, rfl⟩
  | none =>
    rw [target, List.find?_eq_none] at hh
    have := hh (s i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
    simp only [decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
      not_not] at this
    exact (hi this).elim

variable (allowed : (Fin t → Option (Fin E)) → Fin t → Fin E → Bool)

/-- The decisive opening of a run of the tree `a` from the requests `τ`, with
    oracle `H` and secrets `x`: the first opening of the output that is not
    among the replies. It is `none` if the run is stopped or if every opening
    of the output was a reply. -/
def probe (H : X → V) (x : Fin E → X) :
    Tree X V (Fin E) X t → Requests (Fin E) X t → Option X
  | .done _ s, τ => target s τ
  | .query y next, τ => probe H x (next (H y)) τ
  | .request i n next, τ =>
    if (τ i).isNone && allowed τ.asked i n then
      probe H x (next (x n)) (Function.update τ i (some (n, x n)))
    else none

theorem probe_not_opened (H : X → V) (x : Fin E → X) (a : Tree X V (Fin E) X t)
    (τ : Requests (Fin E) X t) {y : X} (h : probe allowed H x a τ = some y) :
    ¬ Opened τ y := by
  induction a generalizing τ with
  | done n s => exact (target_spec h).1
  | query z next ih => exact ih _ _ h
  | request i n next ih =>
    rw [probe] at h
    split at h
    · rename_i hc
      have hi : τ i = none := by
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
        exact hc.1
      intro ho
      refine ih _ _ h (ho.mono fun j z hj => ?_)
      have hji : j ≠ i := fun hji => by rw [hji, hi] at hj; cases hj
      rw [Function.update_of_ne hji, hj]
    · cases h

end defs

/-! ## From a win to the decisive opening -/

section bridge
variable [DecidableEq X] [DecidableEq V] (secrets : ProbComp (Fin E → X))
  (allowed : (Fin t → Option (Fin E)) → Fin t → Fin E → Bool)
  (adm : (Fin t → Fin E) → Bool) (ht : 0 < t)

theorem probe_of_run (H : X → V) (k : (Fin E → X) × (Fin E → V))
    (a : Tree X V (Fin E) X t) (τ : Requests (Fin E) X t)
    {n : Fin t → Fin E} {s : Fin t → X} {τ' : Requests (Fin E) X t}
    (h : run (scheme secrets allowed adm ht) H k a τ = some (n, s, τ')) :
    probe allowed H k.1 a τ = target s τ' := by
  induction a generalizing τ with
  | done n' s' =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl, rfl⟩ := h
    rfl
  | query y next ih => exact ih _ _ h
  | request i n' next ih =>
    rw [run] at h
    rw [probe]
    split at h
    · rename_i hc
      have hc' : ((τ i).isNone && allowed τ.asked i n') = true := hc
      simp only [hc', ↓reduceIte]
      exact ih _ _ h
    · cases h

/-- A winning run ends in an opening that was not a reply and that hashes to
    a commitment. -/
theorem probe_of_wins (H : X → V) (x : Fin E → X) (a : Tree X V (Fin E) X t)
    (h : wins (scheme secrets allowed adm ht) H (x, fun e => H (x e)) a) :
    ∃ y, probe allowed H x a Requests.empty = some y ∧ ∃ e, H y = H (x e) := by
  obtain ⟨n, s, τ, hrun, hver, hmall⟩ := h
  have hp := probe_of_run secrets allowed adm ht H (x, fun e => H (x e)) a _ hrun
  have hver' : adm n = true ∧ ∀ i, H (s i) = H (x (n i)) := by
    simpa [scheme] using hver
  have hex : ∃ i, ¬ Opened τ (s i) := by
    by_contra hall
    push Not at hall
    exact hmall ⟨hver, hall⟩
  obtain ⟨y, hy⟩ := target_exists hex
  obtain ⟨_, i, rfl⟩ := target_spec hy
  exact ⟨s i, by rw [hp, hy], n i, hver'.2 i⟩

end bridge

/-! ## Another preimage of a commitment -/

section preimage
variable [DecidableEq X] (allowed : (Fin t → Option (Fin E)) → Fin t → Fin E → Bool)

/-- The oracle interface of a table `H : X → V`. -/
abbrev Spec (X V : Type) := X →ₒ V

/-- The run of a tree as a program that reads a table: its oracle queries,
    followed by one read at the decisive opening. -/
def prog (x : Fin E → X) :
    Tree X V (Fin E) X t → Requests (Fin E) X t → OracleComp (Spec X V) Unit
  | .done _ s, τ =>
    match target s τ with
    | some y => do
      let _ ← (Spec X V).query y
      return ()
    | none => pure ()
  | .query y next, τ => do
    let v ← (Spec X V).query y
    prog x (next v) τ
  | .request i n next, τ =>
    if (τ i).isNone && allowed τ.asked i n then
      prog x (next (x n)) (Function.update τ i (some (n, x n)))
    else pure ()

theorem prog_budget (x : Fin E → X) (a : Tree X V (Fin E) X t) (τ : Requests (Fin E) X t)
    (q : ℕ) (hq : a.Within q) : IsTotalQueryBound (prog allowed x a τ) (q + 1) := by
  induction a generalizing τ q with
  | done n s =>
    rw [prog]
    split
    · simp only [isTotalQueryBound_query_bind_iff]
      exact ⟨by omega, fun _ => trivial⟩
    · trivial
  | query y next ih =>
    cases hq with
    | query _ _ q hq =>
      simp only [prog, isTotalQueryBound_query_bind_iff]
      exact ⟨by omega, fun v => ih v τ q (hq v)⟩
  | request i n next ih =>
    cases hq with
    | request _ _ _ _ hq =>
      rw [prog]
      split
      · exact ih _ _ _ (hq _)
      · trivial

theorem probe_mem_log (H : X → V) (x : Fin E → X) (a : Tree X V (Fin E) X t)
    (τ : Requests (Fin E) X t) {y : X} (h : probe allowed H x a τ = some y) :
    ⟨y, H y⟩ ∈ tableQueryLog (prog allowed x a τ) H := by
  induction a generalizing τ with
  | done n s =>
    rw [probe] at h
    simp only [prog, h, tableQueryLog_query_bind, tableQueryLog_pure, List.mem_cons_self]
  | query z next ih =>
    simp only [prog, tableQueryLog_query_bind]
    exact List.mem_cons_of_mem _ (ih _ _ h)
  | request i n next ih =>
    rw [probe] at h
    rw [prog]
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      exact ih _ _ h
    · cases h

variable [Fintype X] [Fintype V] [SampleableType V]

/-- For fixed secrets, the decisive opening is a point outside the secrets
    that hashes to one of the `E` commitments with probability at most
    `(Q+1)·E/|V|`. -/
theorem preimage_le (x : Fin E → X) (adv : Adversary X V (Fin E → V) (Fin E) X t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let H ← $ᵗ (X → V); let a ← adv (fun e => H (x e))}[
      ∃ y, probe allowed H x a Requests.empty = some y ∧ y ∉ Set.range x ∧
        ∃ e, H y = H (x e)] ≤ ((Q + 1 : ℕ) : ℝ≥0∞) * ((E : ℝ≥0∞) / Fintype.card V) := by
  classical
  let L := List.ofFn x
  have hL : ∀ y, y ∈ L ↔ y ∈ Set.range x := fun y => by simp [L, List.mem_ofFn]
  rw [prEvent_mix L]
  have hx : ∀ (w g : X → V) (e : Fin E), mix L w g (x e) = w (x e) := fun w g e => by
    simp [mix, (hL (x e)).mpr ⟨e, rfl⟩]
  simp only [hx]
  refine prEvent_bind_le _ _ fun w _ => ?_
  rw [prEvent_bind_map_swap]
  refine prEvent_bind_le _ _ fun a ha => ?_
  let c : (Spec X V).QueryCache := QueryCache.ofFn fun y => if y ∈ L then some (w y) else none
  have hc : ∀ g, completeTable c g = mix L w g := fun g => by
    funext y
    by_cases hy : y ∈ L <;> simp [completeTable, c, mix, hy]
  let bad : X → (X → V) → Prop := fun y T => y ∉ Set.range x ∧ ∃ e, T y = T (x e)
  have hbad : ∀ (y : X) (g : X → V),
      Pr{let u ← $ᵗ V}[bad y (Function.update g y u)] ≤ (E : ℝ≥0∞) / Fintype.card V := by
    intro y g
    refine le_trans (prEvent_mono _ _ (fun u => ∃ e, g (x e) = u) ?_)
      (SampleableType.prEvent_uniformSample_exists_eq_le (fun e => g (x e)))
    rintro u ⟨hy, e, he⟩
    have hne : x e ≠ y := fun h => hy ⟨e, h⟩
    rw [Function.update_self, Function.update_of_ne hne] at he
    exact ⟨e, he.symm⟩
  refine le_trans (prEvent_mono _ _ _ ?_)
    (prEvent_freshBadQuery_le (prog allowed x a Requests.empty) (Q + 1)
      (prog_budget allowed x a _ Q (hQ _ a ha)) c bad _ hbad)
  rintro g ⟨y, hy, hny, he⟩
  refine ⟨⟨y, mix L w g y⟩, ?_, ?_, ?_⟩
  · rw [hc]
    exact probe_mem_log allowed _ x a _ hy
  · simp [c, mt (hL y).mp hny]
  · rw [hc]
    obtain ⟨e, he⟩ := he
    exact ⟨hny, e, by rw [hx]; exact he⟩

end preimage

/-! ## Guessing a secret that was not opened -/

section guessing
variable [DecidableEq X] (allowed : (Fin t → Option (Fin E)) → Fin t → Fin E → Bool)

/-- The points that a run names before an entry of `T` is requested: its
    oracle queries and its decisive opening. The run is stopped at a request
    for an entry of `T`, so the list does not depend on the secrets of `T`. -/
def simProbes (T : Finset (Fin E)) (H : X → V) (x : Fin E → X) :
    Tree X V (Fin E) X t → Requests (Fin E) X t → List X
  | .done _ s, τ => (target s τ).toList
  | .query y next, τ => y :: simProbes T H x (next (H y)) τ
  | .request i n next, τ =>
    if (τ i).isNone && allowed τ.asked i n then
      if n ∈ T then [] else simProbes T H x (next (x n)) (Function.update τ i (some (n, x n)))
    else []

/-- Let `v` be the secret of every entry of `T`. If the real run, whose oracle
    has a fresh value at `v`, ends in `v` without having opened it, then the
    stopped run names `v`. -/
theorem mem_simProbes (T : Finset (Fin E)) (H : X → V) (x : Fin E → X) (v : X)
    (hT : ∀ e ∈ T, x e = v) (u : V) (a : Tree X V (Fin E) X t) (τ : Requests (Fin E) X t)
    (h : probe allowed (Function.update H v u) x a τ = some v) :
    v ∈ simProbes allowed T H x a τ := by
  induction a generalizing τ with
  | done n s =>
    rw [probe] at h
    simp [simProbes, h]
  | query y next ih =>
    rw [probe] at h
    rw [simProbes]
    by_cases hy : y = v
    · simp [hy]
    · rw [Function.update_of_ne hy] at h
      exact List.mem_cons_of_mem _ (ih _ _ h)
  | request i n next ih =>
    rw [probe] at h
    rw [simProbes]
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      by_cases hn : n ∈ T
      · exact absurd ⟨i, by simp [hT n hn]⟩ (probe_not_opened allowed _ _ _ _ h)
      · simp only [hn, ↓reduceIte]
        exact ih _ _ h
    · cases h

theorem simProbes_update (T : Finset (Fin E)) (H : X → V) (x : Fin E → X) (e : Fin E)
    (he : e ∈ T) (w : X) (a : Tree X V (Fin E) X t) (τ : Requests (Fin E) X t) :
    simProbes allowed T H (Function.update x e w) a τ = simProbes allowed T H x a τ := by
  induction a generalizing τ with
  | done n s => rfl
  | query y next ih => simp only [simProbes, ih]
  | request i n next ih =>
    simp only [simProbes]
    split
    · split
      · rfl
      · rename_i hn
        have hne : n ≠ e := fun h => hn (h ▸ he)
        rw [Function.update_of_ne hne]
        exact ih _ _
    · rfl

theorem simProbes_length (T : Finset (Fin E)) (H : X → V) (x : Fin E → X)
    (a : Tree X V (Fin E) X t) (τ : Requests (Fin E) X t) (q : ℕ) (hq : a.Within q) :
    (simProbes allowed T H x a τ).length ≤ q + 1 := by
  induction a generalizing τ q with
  | done n s =>
    rw [simProbes]
    cases target s τ <;> simp
  | query y next ih =>
    cases hq with
    | query _ _ q hq =>
      simp only [simProbes, List.length_cons]
      exact Nat.succ_le_succ (ih _ τ q (hq _))
  | request i n next ih =>
    cases hq with
    | request _ _ _ _ hq =>
      rw [simProbes]
      split
      · split
        · simp
        · exact ih _ _ _ (hq _)
      · simp

variable [Fintype X] [SampleableType V]

/-- The decisive opening is the secret of the entry `e₀`, and the entries with
    that secret are exactly `e₀` and those in `S`: probability at most
    `(Q+1)·ε^(|S|+1)`. The commitments of these entries are equal and fresh
    until the run names their secret, and the run does not depend on the
    secret before that. -/
theorem class_hit_le (secrets : ProbComp (Fin E → X)) (ε : ℝ≥0∞) (hε : GuessBound secrets ε)
    (adv : Adversary X V (Fin E → V) (Fin E) X t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q)
    (e₀ : Fin E) (S : Finset (Fin E)) (he₀ : e₀ ∉ S) :
    Pr{let H ← $ᵗ (X → V); let x ← secrets; let a ← adv (fun e' => H (x e'))}[
      (∀ e', x e' = x e₀ ↔ e' = e₀ ∨ e' ∈ S) ∧
        probe allowed H x a Requests.empty = some (x e₀)] ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * ε ^ (S.card + 1) := by
  classical
  let T : Finset (Fin E) := insert e₀ S
  have hTmem : ∀ e, e ∈ T ↔ e = e₀ ∨ e ∈ S := fun e => Finset.mem_insert
  let G : (Fin E → X) → ProbComp (List X) := fun x => do
    let u ← $ᵗ V
    let H ← $ᵗ (X → V)
    let a ← adv (fun e' => if e' ∈ T then u else H (x e'))
    return simProbes allowed T H x a Requests.empty
  have hinv : ∀ e, e = e₀ ∨ e ∈ S → ∀ f w, G (Function.update f e w) = G f := by
    intro e he f w
    have heT : e ∈ T := (hTmem e).mpr he
    have h1 : ∀ (u : V) (H : X → V),
        (fun e' => if e' ∈ T then u else H (Function.update f e w e')) =
          fun e' => if e' ∈ T then u else H (f e') := by
      intro u H
      funext e'
      by_cases h : e' ∈ T
      · simp [h]
      · have hne : e' ≠ e := fun h' => h (h' ▸ heT)
        simp [h, Function.update_of_ne hne]
    simp only [G, h1, simProbes_update allowed T _ f e heT w]
  have hlen : ∀ f, ∀ L ∈ support (G f), L.length ≤ Q + 1 := by
    intro f L hL
    simp only [G] at hL
    rw [mem_support_bind_iff] at hL
    obtain ⟨u, _, hL⟩ := hL
    rw [mem_support_bind_iff] at hL
    obtain ⟨H, _, hL⟩ := hL
    rw [mem_support_bind_iff] at hL
    obtain ⟨a, ha, hL⟩ := hL
    simp only [support_pure, Set.mem_singleton_iff] at hL
    rw [hL]
    exact simProbes_length allowed T H f a _ Q (hQ _ a ha)
  rw [prEvent_bind_bind_swap]
  refine le_trans (prEvent_bind_mono secrets _
    (fun x => (fun L => (∀ e ∈ S, x e = x e₀) ∧ x e₀ ∈ L) <$> G x) ?_)
    (guess_class_le secrets ε hε e₀ S he₀ G (Q + 1) hinv hlen)
  intro x _
  by_cases hcl : ∀ e', x e' = x e₀ ↔ e' = e₀ ∨ e' ∈ S
  · rw [prEvent_resample (x e₀)]
    have hC : ∀ (u : V) (H : X → V), (fun e' => Function.update H (x e₀) u (x e')) =
        fun e' => if e' ∈ T then u else H (x e') := by
      intro u H
      funext e'
      by_cases h : e' ∈ T
      · have hx : x e' = x e₀ := (hcl e').mpr ((hTmem e').mp h)
        simp [h, hx]
      · have hx : x e' ≠ x e₀ := fun hx => h ((hTmem e').mpr ((hcl e').mp hx))
        simp [h, Function.update_of_ne hx]
    simp only [hC, G, prEvent_norm]
    refine prEvent_bind_mono _ _ _ fun u _ => prEvent_bind_mono _ _ _ fun H _ =>
      prEvent_mono _ _ _ fun a ha => ⟨fun e he => (hcl e).mpr (Or.inr he), ?_⟩
    exact mem_simProbes allowed T H x (x e₀) (fun e he => (hcl e).mpr ((hTmem e).mp he)) u a _ ha.2
  · refine le_trans (prEvent_bind_le _ _ fun H _ => ?_) zero_le
    exact (prEvent_eq_zero_of_forall_not _ _ fun a h => hcl h.1).le

/-- The decisive opening is the secret of the entry `e`, the secrets being
    distinct, with probability at most `(Q+1)·ε`. -/
theorem hit_le (secrets : ProbComp (Fin E → X)) (ε : ℝ≥0∞) (hε : GuessBound secrets ε)
    (adv : Adversary X V (Fin E → V) (Fin E) X t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) (e : Fin E) :
    Pr{let H ← $ᵗ (X → V); let x ← secrets; let a ← adv (fun e' => H (x e'))}[
      Function.Injective x ∧ probe allowed H x a Requests.empty = some (x e)] ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * ε := by
  have h := class_hit_le allowed secrets ε hε adv Q hQ e ∅ (Finset.notMem_empty e)
  simp only [Finset.card_empty, zero_add, pow_one] at h
  refine le_trans ?_ h
  refine prEvent_bind_mono _ _ _ fun H _ => prEvent_bind_mono _ _ _ fun x _ =>
    prEvent_mono _ _ _ fun a ha => ⟨fun e' => ⟨fun h => Or.inl (ha.1 h), fun h => ?_⟩, ha.2⟩
  rcases h with rfl | h
  · rfl
  · exact absurd h (Finset.notMem_empty e')

end guessing

/-! ## Proposition 1 -/

section main
variable [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V] [SampleableType V]
  (secrets : ProbComp (Fin E → X))
  (allowed : (Fin t → Option (Fin E)) → Fin t → Fin E → Bool)
  (adm : (Fin t → Fin E) → Bool) (ht : 0 < t)

omit [Fintype V] in
/-- The game of Definition 4 for the commit-and-reveal signature, written out: sample the
    oracle and the secrets, hand the commitments to the adversary. -/
theorem advantage_eq (adv : Adversary X V (Fin E → V) (Fin E) X t) :
    advantage (scheme secrets allowed adm ht) adv =
      Pr{let H ← $ᵗ (X → V); let x ← secrets; let a ← adv (fun e => H (x e))}[
        wins (scheme secrets allowed adm ht) H (x, fun e => H (x e)) a] := by
  have hk : ∀ H : X → V, (scheme secrets allowed adm ht).keygen H =
      (do let x ← secrets; return (x, fun e => H (x e))) := fun _ => rfl
  have hpk : ∀ k : (Fin E → X) × (Fin E → V), (scheme secrets allowed adm ht).pk k = k.2 :=
    fun _ => rfl
  simp only [advantage, experiment, hk, hpk, prEvent_norm]

/-- The same game as one computation: the oracle, the secrets, and the tree
    that the adversary draws from the commitments. -/
noncomputable def game (adv : Adversary X V (Fin E → V) (Fin E) X t) :
    ProbComp ((X → V) × (Fin E → X) × Tree X V (Fin E) X t) := do
  let H ← $ᵗ (X → V)
  let x ← secrets
  let a ← adv (fun e => H (x e))
  return (H, x, a)

omit [DecidableEq X] [Fintype V] [DecidableEq V] in
theorem prEvent_game (adv : Adversary X V (Fin E → V) (Fin E) X t)
    (ev : (X → V) → (Fin E → X) → Tree X V (Fin E) X t → Prop) :
    Pr{let w ← game secrets adv}[ev w.1 w.2.1 w.2.2] =
      Pr{let H ← $ᵗ (X → V); let x ← secrets; let a ← adv (fun e => H (x e))}[ev H x a] := by
  simp only [game, prEvent_norm]

omit [DecidableEq V] in
/-- The decisive opening is not a secret and hashes to a commitment: probability
    at most `(Q+1)·E/|V|`. -/
theorem preimage_game_le (adv : Adversary X V (Fin E → V) (Fin E) X t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    Pr{let w ← game secrets adv}[∃ y, probe allowed w.1 w.2.1 w.2.2 Requests.empty = some y ∧
      y ∉ Set.range w.2.1 ∧ ∃ e, w.1 y = w.1 (w.2.1 e)] ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * ((E : ℝ≥0∞) / Fintype.card V) := by
  rw [prEvent_game secrets adv (fun H x a => ∃ y, probe allowed H x a Requests.empty = some y ∧
    y ∉ Set.range x ∧ ∃ e, H y = H (x e)), prEvent_bind_bind_swap]
  exact prEvent_bind_le _ _ fun x _ => preimage_le allowed x adv Q hQ

/-- Proposition 1 with the probability of equal secrets as a separate term:
    `(Q+1)·E·(1/|V| + ε) + Pr[two entries have the same secret]`. -/
theorem advantage_le_add_collision (ε : ℝ≥0∞) (hε : GuessBound secrets ε)
    (adv : Adversary X V (Fin E → V) (Fin E) X t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage (scheme secrets allowed adm ht) adv ≤
      (Q + 1) * E * ((Fintype.card V : ℝ≥0∞)⁻¹ + ε) +
        Pr{let x ← secrets}[¬ Function.Injective x] := by
  classical
  let A : (X → V) → (Fin E → X) → Tree X V (Fin E) X t → Prop := fun H x a =>
    ∃ y, probe allowed H x a Requests.empty = some y ∧ y ∉ Set.range x ∧ ∃ e, H y = H (x e)
  let C : Fin E → (X → V) → (Fin E → X) → Tree X V (Fin E) X t → Prop := fun e H x a =>
    Function.Injective x ∧ probe allowed H x a Requests.empty = some (x e)
  have hB : Pr{let w ← game secrets adv}[¬ Function.Injective w.2.1] ≤
      Pr{let x ← secrets}[¬ Function.Injective x] := by
    rw [prEvent_game secrets adv (fun _ x _ => ¬ Function.Injective x)]
    refine prEvent_bind_le _ _ fun H _ => ?_
    have hr : (fun x : Fin E → X => ¬ Function.Injective x) <$> secrets =
        secrets >>= fun x => pure (¬ Function.Injective x) := (bind_pure_comp _ _).symm
    rw [hr]
    refine prEvent_bind_mono _ _ _ fun x _ => ?_
    by_cases hx : Function.Injective x
    · exact (prEvent_const_of_not _ (not_not.mpr hx)).le.trans zero_le
    · simp [hx]
  have hC : ∀ e, Pr{let w ← game secrets adv}[C e w.1 w.2.1 w.2.2] ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * ε := fun e => by
    rw [prEvent_game secrets adv (C e)]
    exact hit_le allowed secrets ε hε adv Q hQ e
  calc _ = Pr{let w ← game secrets adv}[wins (scheme secrets allowed adm ht) w.1
          (w.2.1, fun e => w.1 (w.2.1 e)) w.2.2] := by
        rw [advantage_eq, prEvent_game secrets adv
          (fun H x a => wins (scheme secrets allowed adm ht) H (x, fun e => H (x e)) a)]
    _ ≤ Pr{let w ← game secrets adv}[(A w.1 w.2.1 w.2.2 ∨ ¬ Function.Injective w.2.1) ∨
          ∃ e, C e w.1 w.2.1 w.2.2] := by
        refine prEvent_mono _ _ _ fun w hw => ?_
        obtain ⟨y, hy, e, he⟩ := probe_of_wins secrets allowed adm ht _ _ _ hw
        by_cases hinj : Function.Injective w.2.1
        · by_cases hr : y ∈ Set.range w.2.1
          · obtain ⟨e', rfl⟩ := hr
            exact Or.inr ⟨e', hinj, hy⟩
          · exact Or.inl (Or.inl ⟨y, hy, hr, e, he⟩)
        · exact Or.inl (Or.inr hinj)
    _ ≤ (Pr{let w ← game secrets adv}[A w.1 w.2.1 w.2.2] +
          Pr{let w ← game secrets adv}[¬ Function.Injective w.2.1]) +
          ∑ e, Pr{let w ← game secrets adv}[C e w.1 w.2.1 w.2.2] :=
        (prEvent_or_le _ _ _).trans (add_le_add (prEvent_or_le _ _ _) (prEvent_exists_le _ _))
    _ ≤ (((Q + 1 : ℕ) : ℝ≥0∞) * ((E : ℝ≥0∞) / Fintype.card V) +
          Pr{let x ← secrets}[¬ Function.Injective x]) +
          ∑ _e : Fin E, ((Q + 1 : ℕ) : ℝ≥0∞) * ε :=
        add_le_add (add_le_add (preimage_game_le secrets allowed adv Q hQ) hB)
          (Finset.sum_le_sum fun e _ => hC e)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          div_eq_mul_inv, Nat.cast_add, Nat.cast_one]
        ring

/-- Proposition 1 with the collision term bounded by the guessing probability:
    `(Q+1)·E·(1/|V| + ε) + (E choose 2)·ε`. -/
theorem advantage_le_add_choose (ε : ℝ≥0∞) (hε : GuessBound secrets ε)
    (adv : Adversary X V (Fin E → V) (Fin E) X t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage (scheme secrets allowed adm ht) adv ≤
      (Q + 1) * E * ((Fintype.card V : ℝ≥0∞)⁻¹ + ε) + (E.choose 2 : ℕ) * ε :=
  (advantage_le_add_collision secrets allowed adm ht ε hε adv Q hQ).trans
    (add_le_add le_rfl (not_injective_le secrets ε hε))

/-- Proposition 1 with the constants of the paper, for secrets that are
    always distinct: `(Q+1)·E·(1/|V| + ε)`. -/
theorem advantage_le_of_injective (ε : ℝ≥0∞) (hε : GuessBound secrets ε)
    (hinj : ∀ x ∈ support secrets, Function.Injective x)
    (adv : Adversary X V (Fin E → V) (Fin E) X t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage (scheme secrets allowed adm ht) adv ≤
      (Q + 1) * E * ((Fintype.card V : ℝ≥0∞)⁻¹ + ε) := by
  have h := advantage_le_add_collision secrets allowed adm ht ε hε adv Q hQ
  rwa [prEvent_eq_zero_of_forall_mem_support secrets _ (fun x hx h => h (hinj x hx)),
    add_zero] at h

/-- Proposition 1 (`prop:hash`) for plain commitments, in the random-oracle
    model, for an arbitrary distribution of the secrets. If every secret has
    guessing probability at most `ε` given the others, an adversary with at
    most `Q` oracle queries wins the game of Definition 4 with probability at
    most `(Q+1)·E·(1/|V| + ε·(1+ε)^(E-1))`. The factor `(1+ε)^(E-1)` accounts
    for entries with equal secrets: a secret shared by `k` entries is named
    with probability at most `(Q+1)·ε^k`. -/
theorem advantage_le (ε : ℝ≥0∞) (hε : GuessBound secrets ε)
    (adv : Adversary X V (Fin E → V) (Fin E) X t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q) :
    advantage (scheme secrets allowed adm ht) adv ≤
      (Q + 1) * E * ((Fintype.card V : ℝ≥0∞)⁻¹ + ε * (1 + ε) ^ (E - 1)) := by
  classical
  let A : (X → V) → (Fin E → X) → Tree X V (Fin E) X t → Prop := fun H x a =>
    ∃ y, probe allowed H x a Requests.empty = some y ∧ y ∉ Set.range x ∧ ∃ e, H y = H (x e)
  let C : Fin E → Finset (Fin E) → (X → V) → (Fin E → X) → Tree X V (Fin E) X t → Prop :=
    fun e₀ S H x a => (∀ e', x e' = x e₀ ↔ e' = e₀ ∨ e' ∈ S) ∧
      probe allowed H x a Requests.empty = some (x e₀)
  let P : Fin E → Finset (Finset (Fin E)) := fun e₀ => (Finset.univ.erase e₀).powerset
  have hC : ∀ e₀, ∀ S ∈ P e₀, Pr{let w ← game secrets adv}[C e₀ S w.1 w.2.1 w.2.2] ≤
      ((Q + 1 : ℕ) : ℝ≥0∞) * ε ^ (S.card + 1) := by
    intro e₀ S hS
    rw [prEvent_game secrets adv (C e₀ S)]
    refine class_hit_le allowed secrets ε hε adv Q hQ e₀ S fun h => ?_
    exact Finset.notMem_erase e₀ _ (Finset.mem_powerset.mp hS h)
  have hsum : ∀ e₀ : Fin E, ∑ S ∈ P e₀, ((Q + 1 : ℕ) : ℝ≥0∞) * ε ^ (S.card + 1) =
      ((Q + 1 : ℕ) : ℝ≥0∞) * (ε * (1 + ε) ^ (E - 1)) := by
    intro e₀
    have h := Finset.sum_pow_mul_eq_add_pow ε (1 : ℝ≥0∞) (Finset.univ.erase e₀)
    simp only [one_pow, mul_one, Finset.card_erase_of_mem (Finset.mem_univ e₀),
      Finset.card_univ, Fintype.card_fin] at h
    calc ∑ S ∈ P e₀, ((Q + 1 : ℕ) : ℝ≥0∞) * ε ^ (S.card + 1)
        = ((Q + 1 : ℕ) : ℝ≥0∞) * (ε * ∑ S ∈ P e₀, ε ^ S.card) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [pow_succ]
          ring
      _ = _ := by rw [h, add_comm ε 1]
  calc _ = Pr{let w ← game secrets adv}[wins (scheme secrets allowed adm ht) w.1
          (w.2.1, fun e => w.1 (w.2.1 e)) w.2.2] := by
        rw [advantage_eq, prEvent_game secrets adv
          (fun H x a => wins (scheme secrets allowed adm ht) H (x, fun e => H (x e)) a)]
    _ ≤ Pr{let w ← game secrets adv}[A w.1 w.2.1 w.2.2 ∨
          ∃ e₀, ∃ S ∈ P e₀, C e₀ S w.1 w.2.1 w.2.2] := by
        refine prEvent_mono _ _ _ fun w hw => ?_
        obtain ⟨y, hy, e, he⟩ := probe_of_wins secrets allowed adm ht _ _ _ hw
        by_cases hr : y ∈ Set.range w.2.1
        · obtain ⟨e₀, rfl⟩ := hr
          refine Or.inr ⟨e₀, (Finset.univ.filter fun e' => w.2.1 e' = w.2.1 e₀).erase e₀,
            ?_, ?_, hy⟩
          · exact Finset.mem_powerset.mpr (Finset.erase_subset_erase _ (Finset.subset_univ _))
          · intro e'
            by_cases h : e' = e₀
            · simp [h]
            · simp [h]
        · exact Or.inl ⟨y, hy, hr, e, he⟩
    _ ≤ Pr{let w ← game secrets adv}[A w.1 w.2.1 w.2.2] +
          ∑ e₀, ∑ S ∈ P e₀, Pr{let w ← game secrets adv}[C e₀ S w.1 w.2.1 w.2.2] :=
        (prEvent_or_le _ _ _).trans (add_le_add le_rfl ((prEvent_exists_le _ _).trans
          (Finset.sum_le_sum fun e₀ _ => prEvent_exists_finset_le _ _ _)))
    _ ≤ ((Q + 1 : ℕ) : ℝ≥0∞) * ((E : ℝ≥0∞) / Fintype.card V) +
          ∑ _e₀ : Fin E, ((Q + 1 : ℕ) : ℝ≥0∞) * (ε * (1 + ε) ^ (E - 1)) := by
        refine add_le_add (preimage_game_le secrets allowed adv Q hQ)
          (Finset.sum_le_sum fun e₀ _ => ?_)
        rw [← hsum e₀]
        exact Finset.sum_le_sum fun S hS => hC e₀ S hS
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          div_eq_mul_inv, Nat.cast_add, Nat.cast_one]
        ring

omit [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V] [SampleableType V] in
/-- `(1+ε)^n ≤ 1 + 2nε` as long as `2nε ≤ 1`. -/
theorem one_add_pow_le (ε : ℝ≥0∞) (n : ℕ) (h : 2 * (n : ℝ≥0∞) * ε ≤ 1) :
    (1 + ε) ^ n ≤ 1 + 2 * (n : ℝ≥0∞) * ε := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk : 2 * (k : ℝ≥0∞) * ε ≤ 1 := le_trans (by gcongr; exact Nat.le_succ k) h
    calc (1 + ε) ^ (k + 1) = (1 + ε) ^ k * (1 + ε) := pow_succ _ _
      _ ≤ (1 + 2 * (k : ℝ≥0∞) * ε) * (1 + ε) := by gcongr; exact ih hk
      _ = 1 + 2 * (k : ℝ≥0∞) * ε + ε + 2 * (k : ℝ≥0∞) * ε * ε := by ring
      _ ≤ 1 + 2 * (k : ℝ≥0∞) * ε + ε + 1 * ε := by gcongr
      _ = 1 + 2 * ((k + 1 : ℕ) : ℝ≥0∞) * ε := by push_cast; ring

/-- Proposition 1 with an explicit second-order term: if `2·(E-1)·ε ≤ 1`, the
    advantage is at most `(Q+1)·E·(1/|V| + ε + 2·(E-1)·ε²)`. -/
theorem advantage_le_second_order (ε : ℝ≥0∞) (hε : GuessBound secrets ε)
    (adv : Adversary X V (Fin E → V) (Fin E) X t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q)
    (hsmall : 2 * ((E - 1 : ℕ) : ℝ≥0∞) * ε ≤ 1) :
    advantage (scheme secrets allowed adm ht) adv ≤
      (Q + 1) * E * ((Fintype.card V : ℝ≥0∞)⁻¹ + ε + 2 * ((E - 1 : ℕ) : ℝ≥0∞) * ε ^ 2) :=
  calc _ ≤ (Q + 1) * E * ((Fintype.card V : ℝ≥0∞)⁻¹ + ε * (1 + ε) ^ (E - 1)) :=
        advantage_le secrets allowed adm ht ε hε adv Q hQ
    _ ≤ (Q + 1) * E * ((Fintype.card V : ℝ≥0∞)⁻¹ +
          ε * (1 + 2 * ((E - 1 : ℕ) : ℝ≥0∞) * ε)) := by
        gcongr
        exact one_add_pow_le ε (E - 1) hsmall
    _ = _ := by ring

/-- Proposition 1 with the constants printed in the paper,
    `(Q+1)·E·(2/|V| + ε)`. The factor 2 on the hash term, which the paper
    needs for hash chains, absorbs the second-order term for equal secrets as
    soon as `2·(E-1)·ε ≤ 1` and `2·(E-1)·ε² ≤ 1/|V|`. With `ε = 2^{-χ}` and
    `|V| = 2^b` the second condition is `2χ ≥ b + 1 + log₂ (E-1)`. -/
theorem advantage_le_paper (ε : ℝ≥0∞) (hε : GuessBound secrets ε)
    (adv : Adversary X V (Fin E → V) (Fin E) X t) (Q : ℕ)
    (hQ : ∀ p, ∀ a ∈ support (adv p), a.Within Q)
    (hsmall : 2 * ((E - 1 : ℕ) : ℝ≥0∞) * ε ≤ 1)
    (hsq : 2 * ((E - 1 : ℕ) : ℝ≥0∞) * ε ^ 2 ≤ (Fintype.card V : ℝ≥0∞)⁻¹) :
    advantage (scheme secrets allowed adm ht) adv ≤
      (Q + 1) * E * (2 * (Fintype.card V : ℝ≥0∞)⁻¹ + ε) :=
  calc _ ≤ (Q + 1) * E * ((Fintype.card V : ℝ≥0∞)⁻¹ + ε +
          2 * ((E - 1 : ℕ) : ℝ≥0∞) * ε ^ 2) :=
        advantage_le_second_order secrets allowed adm ht ε hε adv Q hQ hsmall
    _ ≤ (Q + 1) * E * ((Fintype.card V : ℝ≥0∞)⁻¹ + ε + (Fintype.card V : ℝ≥0∞)⁻¹) := by
        gcongr
    _ = _ := by ring

end main

end Introspection.Malleable.CommitReveal

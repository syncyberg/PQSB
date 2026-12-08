import Introspection.Signer

namespace Introspection

theorem virtual_bind (t : SignTree N S A) (f : A → SignTree N S Z) :
    (t.bind f).virtualRun =
      ((f t.virtualRun.1).virtualRun.1, t.virtualRun.2 ++ (f t.virtualRun.1).virtualRun.2) := by
  induction t with
  | done z => rfl
  | ask a next ih => simp [SignTree.bind, SignTree.virtualRun, ih]

theorem slot_marked (slot : List (Attempt N S)) (p : N × S)
    (h : (scanSlot slot).virtualRun.1 = some p) :
    ∃ a ∈ (scanSlot slot).virtualRun.2, (a.nonce,a.sig) = p ∧ a.coin = true := by
  induction slot with
  | nil => simp [scanSlot, SignTree.virtualRun] at h
  | cons a xs ih =>
    cases hb : a.coin with
    | false =>
      simp [scanSlot, SignTree.virtualRun, hb] at h ⊢
      obtain ⟨x,hx,hp,ht⟩ := ih h
      exact ⟨x,hx,hp,ht⟩
    | true =>
      simp [scanSlot, SignTree.virtualRun, hb] at h ⊢
      exact h

theorem returned_marked (slots : List (List (Attempt N S))) (out : List (N × S))
    (h : (sign slots).virtualRun.1 = some out) (p : N × S) (hp : p ∈ out) :
    ∃ a ∈ (sign slots).virtualRun.2, (a.nonce,a.sig) = p ∧ a.coin = true := by
  induction slots generalizing out p with
  | nil => simp [sign, SignTree.virtualRun] at h; subst out; simp at hp
  | cons slot slots ih =>
    simp only [sign, virtual_bind] at h ⊢
    cases hs : (scanSlot slot).virtualRun.1 with
    | none => simp [hs, SignTree.virtualRun] at h
    | some v =>
      cases ht : (sign slots).virtualRun.1 with
      | none => simp [hs, virtual_bind, ht, SignTree.virtualRun] at h
      | some vs =>
        simp [hs,virtual_bind,ht,SignTree.virtualRun] at h ⊢
        subst out
        rcases List.mem_cons.mp hp with rfl | hin
        · obtain ⟨a,ha,hp,hm⟩ := slot_marked slot p hs
          exact ⟨a,Or.inl ha,hp,hm⟩
        · obtain ⟨a,ha,hp,hm⟩ := ih vs ht p hin
          exact ⟨a,Or.inr ha,hp,hm⟩

/-- Deterministic adaptive puzzle client. Randomized clients are obtained
    by fixing their private coins. A transcript records all actual query labels. -/
inductive ClientTree (X A : Type) where
  | done (result : A)
  | ask (input : X) (next : Bool → ClientTree X A)

def observe (t : ClientTree X A) (o : X → Bool) : A × List X :=
  match t with
  | .done a => (a, [])
  | .ask x next =>
    let r := observe (next (o x)) o
    (r.1, x :: r.2)

theorem observe_congr (t : ClientTree X A) (o o' : X → Bool)
    (h : ∀ x ∈ (observe t o).2, o x = o' x) : observe t o = observe t o' := by
  induction t with
  | done a => rfl
  | ask x next ih =>
    have he := h x (by simp [observe])
    have ht := ih (o x) (fun y hy => h y (by simp [observe, hy]))
    simp only [observe, ← he, ht]

def disclosed [DecidableEq S] (r : Option (List (N × S))) (s : S) : Bool :=
  r.any (fun v => v.any (fun p => decide (p.2 = s)))

/-- On the signing row the simulated oracle overrides only disclosed signatures. -/
def overlay [DecidableEq M] [DecidableEq S] (base : M × S → Bool) (m : M)
    (r : Option (List (N × S))) (x : M × S) : Bool :=
  if x.1 = m ∧ disclosed r x.2 then true else base x

def cached [DecidableEq M] (base : M × S → Bool) (m : M) (c : Cache S) (x : M × S) : Bool :=
  if x.1 = m then (c x.2).getD (base x) else base x

def preCache [DecidableEq M] [DecidableEq S] (base : M × S → Bool)
    (m : M) (pre : List (M × S)) : Cache S :=
  fun s => if (m,s) ∈ pre then some (base (m,s)) else none

/-- Public transcripts following a signature or a timeout. Only queries to
    unreleased signer-touched points can distinguish the two tables. -/
theorem after_signing [DecidableEq M] [DecidableEq S]
    (base : M × S → Bool) (m : M) (pre : List (M × S))
    (slots : List (List (Attempt N S))) (client : ClientTree (M × S) A)
    (hc : NoColl (sign slots).virtualRun.2)
    (hpre : ∀ a ∈ (sign slots).virtualRun.2, (m,a.sig) ∉ pre)
    (hpost : ∀ x ∈ (observe client (overlay base m (sign slots).virtualRun.1)).2,
      x.1 = m → ∀ a ∈ (sign slots).virtualRun.2, a.sig = x.2 →
        disclosed (sign slots).virtualRun.1 x.2 = true) :
    ((sign slots).real (preCache base m pre)).1 = (sign slots).virtualRun.1 ∧
    observe client (cached base m ((sign slots).real (preCache base m pre)).2) =
      observe client (overlay base m (sign slots).virtualRun.1) := by
  have hcpl := signing_coupling (sign slots) (preCache base m pre) hc
    (compatible_of_unqueried _ _ (fun a ha => by simp [preCache, hpre a ha]))
  rw [hcpl]
  refine ⟨rfl,(observe_congr client _ _ ?_).symm⟩
  intro x hx
  rcases x with ⟨msg,s⟩
  by_cases hm : msg = m
  · subst msg
    by_cases hd : disclosed (sign slots).virtualRun.1 s = true
    · obtain ⟨out,ho,p,hp,hs⟩ : ∃ out, (sign slots).virtualRun.1 = some out ∧
          ∃ p ∈ out, p.2 = s := by
        cases hr : (sign slots).virtualRun.1 with
        | none => simp [disclosed,hr] at hd
        | some v =>
          simp [disclosed,hr] at hd
          obtain ⟨n,hn⟩ := hd
          exact ⟨v,rfl,(n,s),hn,rfl⟩
      obtain ⟨a,ha,hp',hmark⟩ := returned_marked slots out ho p hp
      have he : a.sig = s := (congrArg Prod.snd hp').trans hs
      have hval := install_agrees (preCache base m pre) _ hc a ha
      rw [he,hmark] at hval
      simp [overlay,cached,hd,hval]
    · have hmiss : ∀ a ∈ (sign slots).virtualRun.2, s ≠ a.sig := by
        intro a ha he; exact hd (hpost (m,s) hx rfl a ha he.symm)
      rw [show (cached base m (install (preCache base m pre) (sign slots).virtualRun.2) (m,s)) =
            ((preCache base m pre) s).getD (base (m,s)) by
            simp [cached,install_untouched _ _ _ hmiss]]
      simp [overlay,hd,preCache]
      split <;> rfl
  · simp [overlay,cached,hm]

end Introspection

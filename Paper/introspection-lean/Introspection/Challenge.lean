import Introspection.PublicSampling
namespace Introspection.Challenge
open OracleComp OracleSpec Protocol Collision Independent Products SlotSummary PublicSampling BaseGame
open scoped ENNReal
abbrev Parts (P N S : Type) (k : Nat) := Option (N × S) → Fin k → Info P N S

structure Sound (i : Fin k) (parts : Parts P N S k) (pk : P) (nonces : List N) : Prop where
  self : ∀ r, parts r i = ⟨pk,nonces,r⟩
  away : ∀ r j, j ≠ i → parts r j = parts none j

def makeParts (fill : Info P N S → Fin k → Info P N S) (pk : P) (ns : List N) :
    Parts P N S k := fun r => fill ⟨pk,ns,r⟩

theorem sound_of_hole (g : Fin k → ProbComp (Info P N S)) (i : Fin k) (fill : Info P N S → Fin k → Info P N S)
    (h : fill ∈ support (hole k i g)) (pk : P) (ns : List N) : Sound i (makeParts fill pk ns) pk ns :=
  ⟨fun _ => (hole_valid _ _ _ h).1 _,fun _ j hj => (hole_valid _ _ _ h).2 _ _ j hj⟩

theorem public_eq {i : Fin k} {parts : Parts P N S k} (h : Sound i parts pk ns) (r : Option (N × S)) :
    (fun j => (parts r j).pk) = (fun j => (parts none j).pk) := by
  funext j
  by_cases he : j = i
  · subst j; simp [h.self]
  · rw [h.away r j he]

def ready (i : Fin k) (parts : Parts P N S k) := ∀ j, j ≠ i → (parts none j).marked.isSome = true

noncomputable def wanted (i : Fin k) (parts : Parts P N S k) (n : Option N) : Option N := by
  classical exact if ready i parts then n else none

def vector (parts : Parts P N S k) (fallback : N × S) (j : Fin k) :=
  (parts none j).marked.getD fallback

theorem assemble {i : Fin k} {parts : Parts P N S k} (h : Sound i parts pk ns) (n : Option N)
    (f : N → S) (fallback : N × S) :
    let r := n.map (fun x => (x,f x))
    ((wanted i parts n).map (fun x => (x,f x))).map (Embedding.fill i (vector parts fallback)) =
      combine (List.ofFn fun j => (parts r j).marked) := by
  classical
  dsimp only
  by_cases yes : ready i parts
  · cases n with
    | none =>
      simp only [wanted,ite_eq_left yes,Option.map_none]
      exact (combine_none i (by rw [h.self])).symm
    | some x =>
      let pair := (x,f x)
      simp only [wanted,ite_eq_left yes,Option.map_some,Embedding.fill]
      symm
      apply (combine_eq _).mpr
      intro j
      by_cases he : j = i
      · subst j; simp [h.self]
      · rw [h.away _ _ he,Function.update_of_ne he]
        have := yes j he
        cases hm : (parts none j).marked <;> simp_all [vector]
  · obtain ⟨j,hj,hn⟩ : ∃ j, j ≠ i ∧ (parts none j).marked = none := by
      simpa [ready] using yes
    simp only [wanted,ite_eq_right yes,Option.map_none]
    exact (combine_none j (by rw [h.away _ _ hj,hn])).symm

def drawReply (scheme : Scheme K P N S) (key : K) (fallback : S) : Option N → ProbComp S
  | none => pure fallback
  | some n => scheme.sign key n

theorem selected_draw (scheme : Scheme K P N S) (key : K) (ns : Fin B → N) (idx : Option (Fin B))
    (fallback : S) (f : Option (N × S) → ProbComp X) :
    (selected scheme key ns idx >>= f) = (drawReply scheme key fallback (idx.map ns) >>= fun s =>
      f ((idx.map ns).map (fun n => (n,s)))) := by
  cases idx <;> simp [selected,drawReply]

theorem reference_draw [DecidableEq N] [DecidableEq S] (scheme : Scheme K P N S) (key : K)
    (ns : List N) (p : SlotPlan N S) (n : Option N) (fallback : S)
    (hp : p.nonce = none ∨ p.nonce = n) :
    reference scheme key ns p =ᵈ
      (fun s => (extract (scheme.verify (scheme.pk key)) ns (p.view (fun _ => s))).isSome) <$>
        drawReply scheme key fallback n := by
  rcases hp with h | h
  · simp only [reference,SlotPlan.view,h,Option.map_none,viewWith]
    exact (OracleComp.EvalDistEq.map_const _ _).symm
  · cases n <;> simp [reference,SlotPlan.view,viewWith,h,drawReply]

section
variable [DecidableEq M] [DecidableEq S]
noncomputable def makePlan (i : Fin k) (parts : Parts P N S k) (n : Option N) (fallback : N × S)
    (a : Adversary M N S) (o : M × S → Bool) :=
  Embedding.plan o a i (wanted i parts n) (vector parts fallback)

theorem nonce (i : Fin k) (parts : Parts P N S k) (n : Option N) (fallback : N × S)
    (a : Adversary M N S) (o : M × S → Bool) :
    (makePlan i parts n fallback a o).nonce = none ∨ (makePlan i parts n fallback a o).nonce = n := by
  classical
  unfold makePlan Embedding.plan
  cases hp : (observe a o).1 <;> by_cases hr : ready i parts <;> simp [hp,wanted,hr]

theorem test [DecidableEq N] {i : Fin k} {parts : Parts P N S k} (h : Sound i parts pk ns)
    (n : Option N) (fallback : N × S) (a : Adversary M N S) (o : M × S → Bool)
    (v : P → N → S → Bool) (s : S) :
    (extract (v pk) ns ((makePlan i parts n fallback a o).view (fun _ => s))).isSome = true ↔
      event v i (parts (n.map (fun x => (x,s)))) a o := by
  rw [extract_iff]
  change HitOrFresh _ _ ((Embedding.plan _ _ _ _ _).view _) ↔ _
  rw [Embedding.plan_correct,assemble h]
  unfold event
  rw [h.self]

end
end Introspection.Challenge

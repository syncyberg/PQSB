import Introspection.Security
import Introspection.CollisionBound

/-! An explicit sampler for the whole finite-domain game. Private coins of
    the client are drawn through its public-key-dependent program. -/
namespace Introspection.Sampled
open OracleComp OracleSpec Protocol RowClient Security Collision Independent BaseGame
open scoped ENNReal

theorem draws_support (sample : ProbComp A) {n : Nat} (v : Fin n → A)
    (hv : v ∈ support (draws sample n)) (i : Fin n) : v i ∈ support sample := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [draws,mem_support_bind_iff] at hv
    obtain ⟨x,hx,hv⟩ := hv
    rw [mem_support_bind_iff] at hv
    obtain ⟨xs,hxs,hv⟩ := hv
    simp only [support_pure,Set.mem_singleton_iff] at hv
    subst v
    cases i using Fin.cases with
    | zero => simpa using hx
    | succ i => simpa using ih xs hxs i

theorem bank_valid [SampleableType N] (scheme : Scheme K P N S) (k B : Nat)
    (b : Fin k → K × (Fin B → N × S)) (hb : b ∈ support (bank scheme k B))
    (i : Fin k) (t : Fin B) :
    scheme.verify (scheme.pk (b i).1) ((b i).2 t).1 ((b i).2 t).2 = true := by
  have hi := draws_support (slot scheme B) b hb i
  rw [slot,mem_support_bind_iff] at hi
  obtain ⟨key,_,hi⟩ := hi
  rw [mem_support_bind_iff] at hi
  obtain ⟨v,hv,hpair⟩ := hi
  simp only [support_pure,Set.mem_singleton_iff] at hpair
  rw [hpair]
  have ht := draws_support (one scheme key) v hv t
  rw [one,mem_support_bind_iff] at ht
  obtain ⟨n,_,ht⟩ := ht
  rw [mem_support_bind_iff] at ht
  obtain ⟨s,hs,ht⟩ := ht
  simp only [support_pure,Set.mem_singleton_iff] at ht
  change scheme.verify (scheme.pk key) (v t).1 (v t).2 = true
  rw [ht]
  exact scheme.correct key n s hs

theorem scan_mem (slot : List (Attempt N S)) (a : Attempt N S)
    (h : a ∈ (scanSlot slot).virtualRun.2) : a ∈ slot := by
  induction slot with
  | nil => simp [scanSlot,SignTree.virtualRun] at h
  | cons x xs ih =>
    cases hc : x.coin
    · simp [scanSlot,SignTree.virtualRun,hc] at h
      exact List.mem_cons.mpr (h.imp_right ih)
    · simp [scanSlot,SignTree.virtualRun,hc] at h
      exact List.mem_cons.mpr (Or.inl h)

abbrev AdversaryGen (P M N S : Type) (k : Nat) :=
  (Fin k → P) → ProbComp (Adversary M N S)

section
variable {M K P N S : Type} {k B D : Nat} [NeZero D] [SampleableType N]
variable [Fintype M] [Fintype S] [DecidableEq M] [DecidableEq S]
variable [Nonempty S] [Nonempty M]

def prepare (scheme : Scheme K P N S)
    (b : Fin k → K × (Fin B → N × S)) (marks : Fin k → Fin B → Fin D)
    (table : M → S → Fin D) (adv : Adversary M N S) : Execution P M N S k :=
  ⟨fun i => scheme.pk (b i).1,
   fun i => List.ofFn fun t =>
     {nonce := ((b i).2 t).1, sig := ((b i).2 t).2, coin := decide (marks i t = 0)},
   fun x => decide (table x.1 x.2 = 0),adv⟩

noncomputable def experiment (scheme : Scheme K P N S) (client : AdversaryGen P M N S k)
    (B D : Nat) [NeZero D] : ProbComp (Execution P M N S k) := do
  let marks ← draws (draws ($ᵗ Fin D) B) k
  let b ← bank scheme k B
  let adv ← client (fun i => scheme.pk (b i).1)
  let table ← $ᵗ (M → S → Fin D)
  return prepare scheme b marks table adv

theorem prepared_correct (scheme : Scheme K P N S) (client : AdversaryGen P M N S k)
    (w : Execution P M N S k) (hw : w ∈ support (experiment scheme client B D)) :
    ∀ i a, a ∈ (scanSlot (w.attempts i)).virtualRun.2 →
      scheme.verify (w.keys i) a.nonce a.sig = true := by
  unfold experiment at hw
  rw [mem_support_bind_iff] at hw
  obtain ⟨marks,_,hw⟩ := hw
  rw [mem_support_bind_iff] at hw
  obtain ⟨b,hb,hw⟩ := hw
  rw [mem_support_bind_iff] at hw
  obtain ⟨adv,_,hw⟩ := hw
  rw [mem_support_bind_iff] at hw
  obtain ⟨table,_,hw⟩ := hw
  simp only [support_pure,Set.mem_singleton_iff] at hw
  subst w
  intro i x hx
  have hm := scan_mem _ _ hx
  obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hm
  exact bank_valid scheme _ _ b hb i t

theorem sampled_decomposition (scheme : Scheme K P N S) (client : AdversaryGen P M N S k) :
    let game := experiment scheme client B D
    Pr{let w ← game}[w.realWin scheme.verify] ≤ Pr{let w ← game}[w.reused scheme.verify] +
      Pr{let w ← game}[w.exposed scheme.verify] + Pr{let w ← game}[w.coll] :=
  real_game_decomposition _ _ (prepared_correct scheme client)

end
end Introspection.Sampled

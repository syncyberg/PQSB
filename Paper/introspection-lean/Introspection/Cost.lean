import Introspection.ClaimThree
import Introspection.StoppingLaw

namespace Introspection.Cost
open Protocol RowClient SlotSummary Tapes CollisionTrace StoppingLaw OracleComp OracleSpec Independent

/-- Count one verification for each candidate examined by the short-circuit
    search. The challenger checking the returned forgery is outside this count. -/
def counted (p : X → Bool) : List X → Option X × Nat
  | [] => (none,0)
  | x :: xs => if p x then (some x,1) else
    let r := counted p xs
    (r.1,r.2+1)

theorem counted_spec (p : X → Bool) (xs : List X) :
    (counted p xs).1 = xs.find? p ∧ (counted p xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [counted]
  | cons x xs ih =>
    cases h : p x <;> simp [counted,h,ih.1,ih.2]

theorem hidden_len (ns : List N) (qs : List S) : (hidden ns qs).length = qs.length * ns.length := by
  induction qs with
  | nil => simp [hidden]
  | cons s qs ih =>
    change ((ns.map (fun n => (n,s))) ++ hidden ns qs).length = (qs.length+1)*ns.length
    simp [ih,Nat.add_mul,Nat.add_comm]

def countedExtract [DecidableEq N] [DecidableEq S] (v : N → S → Bool) (ns : List N)
    (t : View N S) : Option (Extraction N S) × Nat :=
  let pre := counted (admissible v none) (hidden ns t.before)
  match pre.1 with
  | some x => (some ⟨none,x⟩,pre.2)
  | none =>
    let post := counted (admissible v t.released) (hidden ns t.after ++ t.output.toList)
    (post.1.map (fun x => ⟨t.released,x⟩),pre.2+post.2)

theorem work [DecidableEq N] [DecidableEq S] (v : N → S → Bool) (ns : List N) (t : View N S) :
    (countedExtract v ns t).1 = extract v ns t ∧
      (countedExtract v ns t).2 ≤ (t.before.length+t.after.length)*ns.length+1 := by
  have pre := counted_spec (admissible v none) (hidden ns t.before)
  have post := counted_spec (admissible v t.released) (hidden ns t.after ++ t.output.toList)
  have ho : t.output.toList.length ≤ 1 := by cases t.output <;> simp
  have p₁ := pre.2
  have p₂ := post.2
  rw [hidden_len] at p₁
  rw [List.length_append,hidden_len] at p₂
  unfold countedExtract extract
  simp only
  rw [pre.1]
  cases h : (hidden ns t.before).find? (admissible v none) <;>
    simp only [Id.run_pure,post.1,true_and,Nat.add_mul] <;> omega

theorem depth_queries (a : ClientTree X A) (o : X → Bool) (q : Nat) (h : DepthBound a q) :
    (observe a o).2.length ≤ q := by
  induction a generalizing q with
  | done => simp [observe]
  | ask x next ih =>
    cases q with
    | zero => contradiction
    | succ q => simpa [observe] using ih (o x) q (h _)

theorem transcript_queries [DecidableEq M] [DecidableEq S] (a : Adversary M N S) (base : M × S → Bool)
    (r : Reply N S) (q : Nat) (hq : Within r a q) :
    let log := Embedding.logWith base a r
    log.before.length + log.after.length ≤ q := by
  induction a generalizing q with
  | done step =>
    cases step with
    | finish c => simp [Embedding.logWith,observe]
    | request m next => simpa [Embedding.logWith,observe] using depth_queries (next r) _ q hq
  | ask x next ih =>
    cases q with
    | zero => contradiction
    | succ q =>
      have ht := ih (base x) q (hq _)
      unfold Embedding.logWith at ht ⊢
      simp only [observe]
      cases hp : (observe (next (base x)) base).1 <;> simp_all <;> omega

theorem retained_len (m : Fin B → Bool) (ns : Fin B → N) :
    (retained B m ns).length = (stop (List.ofFn m)).length := by
  induction B with
  | zero => rfl
  | succ B ih =>
    cases h : m 0 <;> simp [retained,List.ofFn_succ,stop,advance,h,ih]

/-- Deterministic verification budget for the actual projected view of any
    client. The time needed to generate private randomness is accounted separately. -/
theorem verification_cap [DecidableEq M] [DecidableEq N] [DecidableEq S]
    (a : Adversary M N S) (base : M × S → Bool) (r : Reply N S) (i : Nat)
    (q : Nat) (hq : Within r a q) (m : Fin B → Bool) (ns : Fin B → N) (v : N → S → Bool) :
    (countedExtract v (retained B m ns) (Transcript.atSlot (Embedding.logWith base a r) i)).2 ≤ q*B+1 := by
  have hb : (retained B m ns).length ≤ B := by rw [retained_len]; simpa using stop_le (List.ofFn m)
  refine (work _ _ _).2.trans (Nat.add_le_add_right (Nat.mul_le_mul ?_ hb) 1)
  simpa [Transcript.atSlot] using transcript_queries a base r q hq

/-- Expected verification envelope for a random private capped tape with the
    paper's q-query adversary. q is a deterministic upper bound, so the actual
    query count can be correlated with the stopping time. -/
theorem verification_expectation [NeZero D] (B q : Nat) (ns : Fin B → N) :
    avg (draws ($ᵗ Fin D) B) (fun row =>
      (q:ℝ) * (retained B (fun t => decide (row t = 0)) ns).length + 1) ≤ q*(D:ℝ)+1 := by
  simp_rw [retained_len]
  change avg (draws ($ᵗ Fin D) B) (fun row => (q:ℝ)*(asStop row).length+1) ≤ _
  rw [avg_stop B (fun s => (q:ℝ)*s.length+1),mean_add,mean_const,mean_mul]
  have hd : 1 ≤ (D:ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ D)
  gcongr
  exact mean_length_le D hd B

end Introspection.Cost

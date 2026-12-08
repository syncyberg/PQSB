import Introspection.Collision
import Introspection.Online

namespace Introspection.BaseGame
open OracleComp OracleSpec Collision
open scoped ENNReal

/-- One adaptive signing request, with private randomness allowed afterwards. -/
inductive Move (N S : Type) where
  | finish (candidate : Option (Pair N S))
  | request (nonce : N) (next : S → ProbComp (Option (Pair N S)))

abbrev Attacker (P N S : Type) := P → ProbComp (Move N S)

def accepts [DecidableEq N] [DecidableEq S] (v : N → S → Bool)
    (issued candidate : Option (Pair N S)) : Bool :=
  candidate.any (admissible v issued)

def runMove [DecidableEq N] [DecidableEq S] (scheme : Scheme K P N S) (k : K) :
    Move N S → ProbComp Bool
  | .finish guess => pure (accepts (scheme.verify (scheme.pk k)) none guess)
  | .request n next => do
    let s ← scheme.sign k n
    let guess ← next s
    return accepts (scheme.verify (scheme.pk k)) (some (n,s)) guess

def experiment [DecidableEq N] [DecidableEq S] (scheme : Scheme K P N S)
    (attack : Attacker P N S) : ProbComp Bool := do
  let k ← scheme.keygen
  let move ← attack (scheme.pk k)
  runMove scheme k move

noncomputable def advantage [DecidableEq N] [DecidableEq S] (scheme : Scheme K P N S)
    (attack : Attacker P N S) : ℝ≥0∞ := Pr{let ok ← experiment scheme attack}[ok = true]

def sameAttack [SampleableType N] : Attacker P N S := fun _ => do
  let n ← $ᵗ N
  return .request n fun s => do
    let t ← $ᵗ N
    return some (t,s)

def crossAttack [SampleableType N] (scheme : Scheme K P N S) : Attacker P N S := fun _ => do
  let own ← first scheme
  let n ← $ᵗ N
  return .finish (some (n,own.sig))

section
variable [SampleableType N] [Fintype N] [DecidableEq N] [DecidableEq S]
variable (scheme : Scheme K P N S)

omit [Fintype N] in
theorem same_adv :
    advantage scheme sameAttack = Pr{let z ← samePrefix scheme}[oneQueryWin scheme z] := by
  classical
  unfold advantage
  have eq : experiment scheme sameAttack =
      (fun z => decide (oneQueryWin scheme z)) <$> samePrefix scheme := by
    unfold experiment sameAttack samePrefix first
    simp only [bind_assoc,pure_bind,runMove,map_bind,Functor.map_map]
    congr 1; funext key; congr 1; funext n; congr 1; funext s
    simp only [map_eq_pure_bind]
    congr 1; funext t
    by_cases ht : t = n
    · subst t
      simp [accepts,admissible,oneQueryWin]
    · have hrev := Ne.symm ht
      cases hv : scheme.verify (scheme.pk key) t s <;> simp [accepts,admissible,oneQueryWin,ht,hrev,hv]
  rw [eq,prEvent_map]
  simp

omit [Fintype N] in
theorem cross_adv :
    advantage scheme (crossAttack scheme) = Pr{let z ← crossPrefix scheme}[zeroQueryWin scheme z] := by
  classical
  unfold advantage
  have eq : experiment scheme (crossAttack scheme) =
      (fun z => decide (zeroQueryWin scheme z)) <$> crossPrefix scheme := by
    unfold experiment crossAttack crossPrefix
    simp only [bind_assoc,pure_bind,runMove,map_bind,map_pure]
    congr 1; funext key; congr 1; funext a; congr 1; funext n
    cases hv : scheme.verify (scheme.pk key) n a.sig <;> simp [accepts,admissible,zeroQueryWin,hv]
  rw [eq,prEvent_map]
  simp

theorem same_reduction :
    Pr{let b ← samePrefix scheme >>= ghost scheme}[b = true] ≤
      advantage scheme sameAttack + (Fintype.card N : ℝ≥0∞)⁻¹ := by
  rw [same_adv]
  exact same_key_collision scheme

theorem cross_reduction :
    Pr{let b ← crossPrefix scheme >>= ghost scheme}[b = true] ≤
      advantage scheme (crossAttack scheme) := by
  rw [cross_adv]
  exact different_key_collision scheme

end

def liftMove : OneShot N S → Move N S
  | .stop out => .finish out
  | .query n f => .request n (fun s => pure (f s))

/-- Generate the public part of an embedded-slot simulation using only the
    challenge public key and private randomness. The challenge signature is
    obtained later, on demand. -/
def embedded [DecidableEq N] [DecidableEq S] (verify : P → N → S → Bool)
    (setup : P → ProbComp (List N × SlotPlan N S)) : Attacker P N S :=
  fun pk => (fun s => liftMove (onlineAttack (verify pk) s.1 s.2)) <$> setup pk

def viewWith (p : SlotPlan N S) (issued : Option (Pair N S)) : View N S :=
  ⟨p.before,issued,(p.continueWith issued).1,(p.continueWith issued).2⟩

def reference [DecidableEq N] [DecidableEq S] (scheme : Scheme K P N S) (key : K)
    (ns : List N) (p : SlotPlan N S) : ProbComp Bool :=
  let found := fun r => (extract (scheme.verify (scheme.pk key)) ns (viewWith p r)).isSome
  match p.nonce with
  | none => pure (found none)
  | some n => (fun s => found (some (n,s))) <$> scheme.sign key n

theorem accepts_find [DecidableEq N] [DecidableEq S] (v : N → S → Bool)
    (r : Option (Pair N S)) (xs : List (Pair N S)) :
    accepts v r (xs.find? (admissible v r)) = (xs.find? (admissible v r)).isSome := by
  cases h : xs.find? (admissible v r) with
  | none => rfl
  | some p =>
    change admissible v r p = true
    exact List.find?_some h

/-- Eagerly sampling the potential signing response has the same success
    probability as spending the base query only when the client reaches it. -/
theorem embedded_step [DecidableEq N] [DecidableEq S] (scheme : Scheme K P N S)
    (key : K) (ns : List N) (p : SlotPlan N S) :
    runMove scheme key (liftMove (onlineAttack (scheme.verify (scheme.pk key)) ns p))
      =ᵈ reference scheme key ns p := by
  rcases p with ⟨qs,n,cont⟩
  cases h : (hidden ns qs).find? (admissible (scheme.verify (scheme.pk key)) none) with
  | some x =>
    have hx := List.find?_some h
    cases n with
    | none =>
      simp [onlineAttack,runMove,liftMove,reference,viewWith,extract,h,accepts,hx]
    | some n =>
      simp only [onlineAttack,h,liftMove,runMove,reference,viewWith,extract,Id.run_pure,
        Option.isSome_some,accepts,Option.any_some,hx]
      exact (OracleComp.EvalDistEq.map_const (scheme.sign key n) true).symm
  | none =>
    cases n with
    | none =>
      simp [onlineAttack,h,liftMove,runMove,reference,viewWith,extract,accepts_find,-List.find?_append]
    | some n =>
      simp [onlineAttack,h,liftMove,runMove,reference,viewWith,extract,accepts_find,
        map_eq_pure_bind, -bind_pure_comp,-List.find?_append]

theorem embedded_adv [DecidableEq N] [DecidableEq S] (scheme : Scheme K P N S)
    (setup : P → ProbComp (List N × SlotPlan N S)) :
    advantage scheme (embedded scheme.verify setup) =
    Pr{let ok ← scheme.keygen >>= fun key => setup (scheme.pk key) >>= fun pair =>
      reference scheme key pair.1 pair.2}[ok = true] := by
  unfold advantage experiment embedded
  apply EvalDistEq.prEvent_eq
  apply EvalDistEq.bind_right
  intro key
  simp only [bind_map_left]
  apply EvalDistEq.bind_right
  intro pair
  exact embedded_step _ _ _ _

end Introspection.BaseGame

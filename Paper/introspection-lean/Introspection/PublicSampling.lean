import Introspection.SlotSummary

namespace Introspection.PublicSampling
open OracleComp OracleSpec Protocol BaseGame Collision Independent Products SlotSummary

def selected (scheme : Scheme K P N S) (key : K) (ns : Fin B → N) :
    Option (Fin B) → ProbComp (Option (N × S))
  | none => pure none
  | some t => (fun sig => some (ns t,sig)) <$> scheme.sign key (ns t)

def givenKey [SampleableType N] (scheme : Scheme K P N S) (key : K) (marks : Fin B → Bool) :
    ProbComp (Info P N S) := do
  let ns ← draws ($ᵗ N) B
  let r ← selected scheme key ns (first B marks)
  return ⟨scheme.pk key,retained B marks ns,r⟩

def generate [SampleableType N] (scheme : Scheme K P N S) (marks : Fin B → Bool) :=
  scheme.keygen >>= fun key => givenKey scheme key marks

theorem select_law (scheme : Scheme K P N S) (key : K) (ns : Fin B → N)
    (i : Option (Fin B)) (f : Option (N × S) → ProbComp X) :
    (seq B (fun t => scheme.sign key (ns t)) >>= fun sig => f (i.map fun t => (ns t,sig t))) =ᵈ
        selected scheme key ns i >>= f := by
  cases i with
  | none => simpa only [selected,pure_bind,Option.map_none] using OracleComp.EvalDistEq.bind_const _ _
  | some t =>
    simp only [Option.map_some,selected,bind_map_left]
    refine (Products.split _ t (fun sig => f (some (ns t,sig t)))).trans ?_
    apply EvalDistEq.bind_right
    intro s
    refine (OracleComp.EvalDistEq.bind_congr_of_support _ (g := fun _ => f (some (ns t,s))) ?_).trans
      (OracleComp.EvalDistEq.bind_const _ _)
    intro fill hfill
    rw [(hole_valid _ _ _ hfill).1 s]

/-- All hidden base signatures can be deferred. An unmarked slot uses zero
    base signatures and a marked slot needs a single honest base signature. -/
theorem projected_law [SampleableType N] (scheme : Scheme K P N S) (m : Fin B → Bool) :
    (project scheme m <$> slot scheme B) =ᵈ generate scheme m := by
  simp only [map_eq_pure_bind,slot,generate,bind_assoc,pure_bind]
  apply EvalDistEq.bind_right
  intro key
  unfold givenKey
  rw [← const_seq,← const_seq]
  refine (defer_seq (fun _ : Fin B => ($ᵗ N : ProbComp N)) (fun _ n => scheme.sign key n)
    (fun pairs => pure (project scheme m (key,pairs)))).trans ?_
  apply EvalDistEq.bind_right
  intro ns
  exact select_law scheme key ns (first B m)
    (fun r => pure (Info.mk (scheme.pk key) (retained B m ns) r))

theorem bank_law [SampleableType N] (scheme : Scheme K P N S) (m : Fin k → Fin B → Bool)
    (f : (Fin k → Info P N S) → ProbComp X) :
    (bank scheme k B >>= fun b => f (fun j => project scheme (m j) (b j))) =ᵈ
      seq k (fun j => generate scheme (m j)) >>= f := by
  unfold bank
  rw [← const_seq]
  exact (seq_map _ (fun j => project scheme (m j)) f).trans
    ((congr_seq _ _ (fun j => projected_law scheme (m j))).bind_left f)

end Introspection.PublicSampling

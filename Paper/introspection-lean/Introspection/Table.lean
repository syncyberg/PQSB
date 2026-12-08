import Introspection.RowClient
import VCVio.OracleComp.QueryTracking.RandomOracle.FreshQuery

namespace Introspection.Table
open OracleComp OracleSpec Protocol RowClient
open scoped ENNReal

/-- Restricting a uniform row to any fixed injective set of k coordinates
    leaves exactly k independent uniform digits. The complement may be empty. -/
theorem column_probability [Fintype S] [NeZero D] (s : Fin k → S) (hs : Function.Injective s) :
    Pr{let row ← $ᵗ (S → Fin D)}[∀ i, row (s i) = 0] = ((D : ℝ≥0∞)^k)⁻¹ := by
  classical
  let C := {x : S // x ∉ Set.range s}
  let join (u : Fin k → Fin D) (v : C → Fin D) (x : S) : Fin D :=
    if h : ∃ i, s i = x then u h.choose else v ⟨x,h⟩
  have at_s (u : Fin k → Fin D) (v : C → Fin D) (i : Fin k) : join u v (s i) = u i := by
    have h : ∃ j, s j = s i := ⟨i,rfl⟩
    simp [join,h,hs h.choose_spec]
  have at_c (u : Fin k → Fin D) (v : C → Fin D) (c : C) : join u v c.val = v c := by
    have hn : ¬∃ i, s i = c.val := c.property
    simp only [join,dite_eq_right hn]
    rfl
  have bij : Function.Bijective (Function.uncurry join) := by
    constructor
    · rintro ⟨a,b⟩ ⟨c,d⟩ he
      exact Prod.ext (funext fun i => by simpa [Function.uncurry,at_s] using congrFun he (s i))
        (funext fun x => by simpa [Function.uncurry,at_c] using congrFun he x.val)
    · intro r
      refine ⟨(fun i => r (s i),fun c => r c.val),?_⟩
      funext x
      by_cases hx : ∃ i, s i = x
      · obtain ⟨i,rfl⟩ := hx
        exact at_s _ _ i
      · exact at_c _ _ ⟨x,hx⟩
  rw [← SampleableType.prEvent_uniformSample_pair_of_bijective bij]
  simp_rw [at_s]
  have hf (u : Fin k → Fin D) : (∀ i, u i = 0) ↔ u = fun _ => 0 :=
    ⟨funext, fun h i => congrFun h i⟩
  simp only [prEvent_norm, hf]
  have he := (EvalDistEq.bind_right ($ᵗ (Fin k → Fin D) : ProbComp _)
    (fun (x : Fin k → Fin D) => OracleComp.EvalDistEq.map_const ($ᵗ (C → Fin D) : ProbComp _)
      (x = fun _ => 0))).prEvent_eq id
  calc
    _ = Pr{let x ← $ᵗ (Fin k → Fin D)}[x = fun _ => 0] := by
      simpa only [prEvent_norm,id_eq] using he
    _ = _ := by rw [SampleableType.prEvent_uniformSample_eq_singleton]; simp

section
variable {M N S : Type} {D : Nat} [NeZero D] [DecidableEq M] [DecidableEq S]
abbrev Spec (M S : Type) (D : Nat) := M →ₒ (S → Fin D)
abbrev Prog (M S : Type) (D : Nat) := OracleComp (Spec M S D) Unit

def finalRead (m : M) : Prog M S D := do
  let _ ← (Spec M S D).query m
  return ()

def post (ans : M × S → (S → Fin D) → Bool) :
    ClientTree (M × S) (Candidate M N S) → Prog M S D
  | .done c => finalRead c.1
  | .ask x next => do
    let u ← (Spec M S D).query x.1
    post ans (next (ans x u))

def rawBit (x : M × S) (row : S → Fin D) := decide (row x.2 = 0)
def postBit (m : M) (r : Reply N S) (x : M × S) (row : S → Fin D) :=
  if x.1 = m ∧ disclosed r x.2 then true else rawBit x row

def program (r : Reply N S) : Adversary M N S → Prog M S D
  | .done (.finish c) => finalRead c.1
  | .done (.request m next) => post (postBit m r) (next r)
  | .ask x next => do
    let u ← (Spec M S D).query x.1
    program r (next (rawBit x u))

theorem post_budget (ans : M × S → (S → Fin D) → Bool) (t : ClientTree (M × S) (Candidate M N S))
    (q : Nat) (hq : DepthBound t q) : IsTotalQueryBound (post ans t) (q+1) := by
  induction t generalizing q with
  | done c => simp only [post,finalRead,isTotalQueryBound_query_bind_iff]; exact ⟨by omega, fun _ => trivial⟩
  | ask x next ih =>
    cases q with
    | zero => contradiction
    | succ q =>
      simp only [post,isTotalQueryBound_query_bind_iff]
      exact ⟨by omega,fun row => ih _ q (hq _)⟩

theorem budget (r : Reply N S) (a : Adversary M N S) (q : Nat) (hq : Within r a q) :
    IsTotalQueryBound (program (D := D) r a) (q+1) := by
  induction a generalizing q with
  | done choice =>
    cases choice with
    | finish c => simp only [program,finalRead,isTotalQueryBound_query_bind_iff]; exact ⟨by omega, fun _ => trivial⟩
    | request m next => exact post_budget _ _ _ hq
  | ask x next ih =>
    cases q with
    | zero => contradiction
    | succ q =>
      simp only [program,isTotalQueryBound_query_bind_iff]
      exact ⟨by omega, fun row => ih _ q (hq _)⟩

theorem post_mem (ans : M × S → (S → Fin D) → Bool) (t : ClientTree (M × S) (Candidate M N S))
    (g : M → S → Fin D) :
    let m := (observe t (fun x => ans x (g x.1))).1.1
    ⟨m,g m⟩ ∈ tableQueryLog (post ans t) g := by
  induction t with
  | done x => simp only [post,finalRead,observe,tableQueryLog_query_bind,tableQueryLog_pure,List.mem_cons_self]
  | ask x next ih =>
    simp only [post,tableQueryLog_query_bind,observe]
    exact List.mem_cons_of_mem _ (ih _)

def label (r : Reply N S) (a : Adversary M N S) (g : M → S → Fin D) : M :=
  let o := fun x => rawBit x (g x.1)
  match (observe a o).1 with
  | .finish c => c.1
  | .request m next => (observe (next r) (overlay o m r)).1.1

theorem label_mem (r : Reply N S) (a : Adversary M N S) (g : M → S → Fin D) :
    ⟨label r a g,g (label r a g)⟩ ∈ tableQueryLog (program r a) g := by
  induction a with
  | done step =>
    cases step with
    | finish c => simp only [program,finalRead,label,observe,tableQueryLog_query_bind,tableQueryLog_pure,List.mem_cons_self]
    | request m next => exact post_mem _ _ _
  | ask x next ih =>
    simp only [program,tableQueryLog_query_bind]
    exact List.mem_cons_of_mem _ (ih _)

theorem candidate_bound [Fintype M] [Fintype S] (s : Fin k → S) (hs : Function.Injective s)
    (r : Reply N S) (a : Adversary M N S) (q : Nat) (hq : Within r a q) :
    Pr{let g ← $ᵗ (M → S → Fin D)}[∀ i, g (label r a g) (s i) = 0] ≤ (q+1 : ℝ≥0∞)/D^k := by
  classical
  let bad (m : M) (g : M → S → Fin D) := ∀ i, g m (s i) = 0
  have hb (m : M) (g : M → S → Fin D) :
      Pr{let u ← $ᵗ (S → Fin D)}[bad m (Function.update g m u)] ≤ ((D : ℝ≥0∞)^k)⁻¹ := by
    simpa only [bad,Function.update_self] using (column_probability (D := D) s hs).le
  have upper := prEvent_tableQueryLog_bad_le (program r a) _ (budget r a q hq) bad _ hb
  refine le_trans ?_ (by simpa only [div_eq_mul_inv,Nat.cast_add,Nat.cast_one] using upper)
  apply prEvent_mono
  intro g hg
  exact ⟨⟨_,_⟩,label_mem r a g,hg⟩

end
end Introspection.Table

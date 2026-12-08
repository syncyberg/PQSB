import Introspection.Script.Ideal
import Introspection.Script.Prob

/-! Step 3 of the proof of Theorem 2: variants on a new message.

    In the ideal game the outcome of the signing rounds is fixed before the table `chal`
    is sampled. The set of challenges that admit a variant of the released base signature
    is then fixed too and has measure at most `α`, and the adversary, which reads at most
    `Qc` labels and outputs one more, finds such a label with probability at most
    `(Qc + 1) * α`. -/
namespace Introspection.Script
open OracleComp OracleSpec Malleable
open scoped ENNReal

variable {X V K P N S M R W G L α β : Type} {t T : Nat}

/-- The verifier's read of the challenge at the output label. -/
def finalRead (l : L) : OracleComp (L →ₒ W) Unit := do
  let _ ← (L →ₒ W).query l
  return ()

/-- A strategy as a program that reads the table `chal` through an oracle. Every query to
    `chal` at `l` reads the table at `l`, and the strategy receives `f l u` for the value
    `u` read. Queries to `H` are answered from the fixed table. -/
def Strategy.prog (H : X → V) (f : L → W → W) (leaf : α → OracleComp (L →ₒ W) β) :
    Strategy X V L W α → OracleComp (L →ₒ W) β
  | .done out => leaf out
  | .chal l next => do
    let u ← (L →ₒ W).query l
    prog H f leaf (next (f l u))
  | .hash x next => prog H f leaf (next (H x))

theorem Strategy.prog_budget (H : X → V) (f : L → W → W)
    (leaf : α → OracleComp (L →ₒ W) β) (ok : α → Nat → Prop)
    (hleaf : ∀ out q, ok out q → IsTotalQueryBound (leaf out) (q+1))
    (s : Strategy X V L W α) (q : Nat) (h : s.Within ok q) :
    IsTotalQueryBound (s.prog H f leaf) (q+1) := by
  induction h with
  | done out q hl => exact hleaf out q hl
  | chal l next q _ ih =>
    simp only [prog, isTotalQueryBound_query_bind_iff]
    exact ⟨by omega, fun u => ih _⟩
  | hash x next q _ ih => exact ih (H x)

theorem Strategy.prog_log (H : X → V) (f : L → W → W)
    (leaf : α → OracleComp (L →ₒ W) β) (s : Strategy X V L W α) (g : L → W)
    (q : (_ : L) × W)
    (hq : q ∈ tableQueryLog (leaf (s.run H fun l => f l (g l))) g) :
    q ∈ tableQueryLog (s.prog H f leaf) g := by
  induction s with
  | done out => exact hq
  | chal l next ih =>
    simp only [prog, tableQueryLog_query_bind]
    exact List.mem_cons_of_mem _ (ih _ hq)
  | hash x next ih => exact ih _ hq

/-- The value that the adversary receives for a read `u` of the table at `l`, after the
    signing request for `m`. -/
def patchVal [DecidableEq M] [DecidableEq R] (m : M) (r : Option (R × G × W)) (l : M × R)
    (u : W) : W :=
  patch (fun _ => u) m r l

theorem patch_eq_patchVal [DecidableEq M] [DecidableEq R] (chal : M × R → W) (m : M)
    (r : Option (R × G × W)) : patch chal m r = fun l => patchVal m r l (chal l) := by
  funext l
  rcases r with _ | ⟨ρ, g, w⟩
  · rfl
  · simp only [patchVal, patch, Function.update_apply]

/-- The ideal game for the fixed outcome `r` of the signing rounds, as a program that
    reads `chal` through an oracle and ends with the verifier's read of the output label. -/
def program [DecidableEq M] [DecidableEq R] (H : X → V) (r : Option (R × G × W))
    (a : Tree X V M R W G) : OracleComp ((M × R) →ₒ W) Unit :=
  a.prog H (fun _ u => u) fun
    | .output m ρ _ => finalRead (m, ρ)
    | .request m next =>
      (next (pub r)).prog H (patchVal m r) fun out => finalRead (out.1, out.2.1)

theorem finalRead_budget (l : L) (q : Nat) :
    IsTotalQueryBound (finalRead l : OracleComp (L →ₒ W) Unit) (q+1) := by
  simp only [finalRead, isTotalQueryBound_query_bind_iff]
  exact ⟨by omega, fun _ => trivial⟩

theorem program_budget [DecidableEq M] [DecidableEq R] (H : X → V) (r : Option (R × G × W))
    (a : Tree X V M R W G) (q : Nat) (ha : a.Within q) :
    IsTotalQueryBound (program H r a) (q+1) := by
  refine Strategy.prog_budget H _ _ Move.Within ?_ a q ha
  intro out q' hout
  cases out with
  | output m ρ g => exact finalRead_budget _ _
  | request m next =>
    exact Strategy.prog_budget H _ _ (fun _ _ => True) (fun _ _ _ => finalRead_budget _ _)
      _ _ (hout (pub r))

/-- The program reads the table at the output label of the ideal game. -/
theorem program_log [DecidableEq M] [DecidableEq R] (H : X → V) (r : Option (R × G × W))
    (a : Tree X V M R W G) (chal : M × R → W) (m : M)
    (next : Option (R × G) → Strategy X V (M × R) W (M × R × G))
    (hp : a.run H chal = .request m next) :
    let out := (next (pub r)).run H (patch chal m r)
    (⟨(out.1, out.2.1), chal (out.1, out.2.1)⟩ : (_ : M × R) × W) ∈
      tableQueryLog (program H r a) chal := by
  intro out
  refine Strategy.prog_log H _ _ a chal _ ?_
  rw [hp]
  refine Strategy.prog_log H _ _ _ chal _ ?_
  rw [← patch_eq_patchVal]
  simp only [finalRead, tableQueryLog_query_bind, tableQueryLog_pure, List.mem_cons_self, out]

namespace Construction
variable (c : Construction X V K P N S t W G)

/-- Step 3. For a fixed outcome `r` of the signing rounds, over the uniform table `chal`,
    the adversary outputs a variant of the released base signature that passes the puzzle
    checks on a new message with probability at most `(Qc + 1) * α`. -/
theorem step3 [Fintype M] [Fintype R] [DecidableEq M] [DecidableEq R] [SampleableType W]
    (α : ℝ≥0∞) (hα : c.ForgerBound α) (H : X → V) (k : K) (a : Tree X V M R W G) (Qc : Nat)
    (ha : a.Within Qc) (r : Option (R × G × W))
    (hr : ∀ ρ g w, r = some (ρ, g, w) → c.search H k w = some g) :
    Pr{let chal ← $ᵗ (M × R → W)}[c.varWin H chal k a r] ≤ (Qc + 1) * α := by
  rcases r with _ | ⟨ρ, g₀, w₀⟩
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun chal h => ?_) zero_le
    unfold varWin at h
    cases hp : a.run H chal with
    | output m ρ g => simp [hp] at h
    | request m next =>
      simp only [hp, released] at h
      rw [c.base.mall_empty] at h
      exact h.2.2.2
  · let bad (l : M × R) (chal : M × R → W) : Prop :=
      ∃ g, c.check (c.base.pk k) (chal l) g = true ∧
        c.base.verify H (c.base.pk k) (c.baseOf g).1 (c.baseOf g).2 = true ∧
        c.baseOf g ∈ c.base.mall H (c.base.pk k) (c.full g₀)
    have hbad (l : M × R) (chal : M × R → W) :
        Pr{let u ← $ᵗ W}[bad l (Function.update chal l u)] ≤ α := by
      simpa only [bad, Function.update_self] using hα H k g₀ ⟨w₀, hr ρ g₀ w₀ rfl⟩
    have upper := prEvent_tableQueryLog_bad_le (R := fun _ : M × R => W)
      (program H (some (ρ, g₀, w₀)) a) (Qc+1) (program_budget H _ a Qc ha) bad α hbad
    refine le_trans ?_ (by simpa only [Nat.cast_add, Nat.cast_one] using upper)
    apply prEvent_mono
    intro chal h
    unfold varWin at h
    cases hp : a.run H chal with
    | output m ρ g => simp [hp] at h
    | request m next =>
      simp only [hp] at h
      exact ⟨_, program_log H _ a chal m next hp, _, h.2.1, h.2.2.1, h.2.2.2⟩

end Construction
end Introspection.Script

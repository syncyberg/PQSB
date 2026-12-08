/- The puzzle branch of the pinned script proof with a checker depending
on its output label and complete challenge table. This separates the
unchanged ALL-only source search/simulator from actual non-ALL answers.
The query theorem requires a proved one-cell resampling bound, and the
concrete specialization derives it from a prefix/outside-selected table.

No independent uniform non-ALL answers are sampled in this module. Actual
raw routing to the selected outside-table function remains a separate
implementation obligation with its prediction/collision exceptions. -/
import PQSBImprove.Security.PrefixPuzzle

namespace PQSBImprove.Security.AdaptivePuzzle
open OracleComp OracleSpec Introspection.Script Introspection.Malleable
open scoped ENNReal

variable {X V K P N S M R W G : Type} {components : Nat}
  [DecidableEq M] [DecidableEq R]
  (construction : Construction X V K P N S components W G)

/-- The actual checker is evaluated at the output label and underlying
table. On a new message the patched ALL challenge agrees with that table. -/
def Win (checker : (M × R) → (M × R → W) → G → Bool)
    (oracle : X → V) (table : M × R → W) (key : K)
    (adversary : Tree X V M R W G) (reply : Option (R × G × W)) : Prop :=
  match adversary.run oracle table with
  | .output message nonce payload =>
    construction.base.verify oracle (construction.base.pk key)
      (construction.baseOf payload).1 (construction.baseOf payload).2 = true ∧
        checker (message, nonce) table payload = true
  | .request message next =>
    let output := (next (pub reply)).run oracle (patch table message reply)
    output.1 ≠ message ∧ construction.base.verify oracle (construction.base.pk key)
      (construction.baseOf output.2.2).1 (construction.baseOf output.2.2).2 = true ∧
        checker (output.1, output.2.1) table output.2.2 = true

def Variant (checker : (M × R) → (M × R → W) → G → Bool)
    (oracle : X → V) (table : M × R → W) (key : K)
    (adversary : Tree X V M R W G) (reply : Option (R × G × W)) : Prop :=
  match adversary.run oracle table with
  | .output _ _ _ => False
  | .request message next =>
    let output := (next (pub reply)).run oracle (patch table message reply)
    output.1 ≠ message ∧ checker (output.1, output.2.1) table output.2.2 = true ∧
      construction.base.verify oracle (construction.base.pk key)
        (construction.baseOf output.2.2).1 (construction.baseOf output.2.2).2 = true ∧
      construction.baseOf output.2.2 ∈ construction.base.mall oracle (construction.base.pk key)
        (construction.released reply)

/-- The base-forgery branch is exactly the pinned Bad_H event, so its
Step 2 simulation proof is reused without any checker distribution claim. -/
theorem win_cover (checker : (M × R) → (M × R → W) → G → Bool)
    (oracle : X → V) (table : M × R → W) (key : K)
    (adversary : Tree X V M R W G) (reply : Option (R × G × W))
    (wins : Win construction checker oracle table key adversary reply) :
    construction.badH oracle table key adversary reply ∨
      Variant construction checker oracle table key adversary reply := by
  unfold Win at wins
  unfold Construction.badH Variant
  cases executed : adversary.run oracle table with
  | output message nonce payload =>
    simp only [executed] at wins ⊢
    exact Or.inl wins.1
  | request message next =>
    simp only [executed] at wins ⊢
    obtain ⟨different, verified, checked⟩ := wins
    classical
    by_cases member : construction.baseOf ((next (pub reply)).run oracle (patch table message reply)).2.2 ∈
        construction.base.mall oracle (construction.base.pk key) (construction.released reply)
    · exact Or.inr ⟨different, checked, verified, member⟩
    · exact Or.inl ⟨verified, member⟩

section Probability
variable [Fintype M] [Fintype R] [SampleableType W]

/-- A label/history-dependent puzzle uses the same literal verifier-read
program and Qc+1 budget. The local resampling inequality is explicit. -/
theorem step3 (checker : (M × R) → (M × R → W) → G → Bool)
    (oracle : X → V) (key : K) (adversary : Tree X V M R W G)
    (queries : Nat) (bounded : adversary.Within queries) (reply : Option (R × G × W))
    (reachable : ∀ nonce payload value, reply = some (nonce, payload, value) →
      construction.search oracle key value = some payload)
    (charge : ℝ≥0∞)
    (pointwise : ∀ released, (∃ value, construction.search oracle key value = some released) →
      ∀ label background, Pr{let value ← $ᵗ W}[∃ forged,
        checker label (Function.update background label value) forged = true ∧
        construction.base.verify oracle (construction.base.pk key)
          (construction.baseOf forged).1 (construction.baseOf forged).2 = true ∧
        construction.baseOf forged ∈ construction.base.mall oracle (construction.base.pk key)
          (construction.full released)] ≤ charge) :
    Pr{let table ← $ᵗ (M × R → W)}[Variant construction checker oracle table key adversary reply] ≤
      (queries + 1) * charge := by
  rcases reply with _ | ⟨nonce, released, value⟩
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun table wins => ?_) zero_le
    unfold Variant at wins
    cases executed : adversary.run oracle table with
    | output message nonce payload => simp [executed] at wins
    | request message next =>
      simp only [executed, Construction.released] at wins
      rw [construction.base.mall_empty] at wins
      exact wins.2.2.2
  · let bad (label : M × R) (table : M × R → W) : Prop :=
      ∃ forged, checker label table forged = true ∧
        construction.base.verify oracle (construction.base.pk key)
          (construction.baseOf forged).1 (construction.baseOf forged).2 = true ∧
        construction.baseOf forged ∈ construction.base.mall oracle (construction.base.pk key)
          (construction.full released)
    have localBound label background :
        Pr{let candidate ← $ᵗ W}[bad label (Function.update background label candidate)] ≤ charge :=
      pointwise released ⟨value, reachable nonce released value rfl⟩ label background
    have upper := prEvent_tableQueryLog_bad_le
      (program oracle (some (nonce, released, value)) adversary) (queries + 1)
      (program_budget oracle _ adversary queries bounded) bad charge localBound
    refine le_trans ?_ (by simpa only [Nat.cast_add, Nat.cast_one] using upper)
    apply prEvent_mono
    intro table wins
    unfold Variant at wins
    cases executed : adversary.run oracle table with
    | output message nonce payload => simp [executed] at wins
    | request message next =>
      simp only [executed] at wins
      exact ⟨_, program_log oracle _ adversary table message next executed,
        _, wins.2.1, wins.2.2.1, wins.2.2.2⟩

end Probability
end PQSBImprove.Security.AdaptivePuzzle

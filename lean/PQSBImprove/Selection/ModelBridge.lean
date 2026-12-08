/- Connect the byte-length trace refinement to the existing PQSB pool model. -/
module

public import PQSB.MultiPins113
public import PQSBImprove.Selection.ProgramBridge

@[expose] public section

namespace PQSBImprove.Selection

open PQSB

/-- Raw stack depths and the number of unconsumed numerical copies above the
pool, in the exact order of the 113-commitment `AllBlCllllf` / `422` lock. -/
def depthPlan (w : Fin 8 → Nat) : List (Int × Nat) :=
  [(tagJoin1 w + 3, 3), (w 0, 2), (w 1, 1), (tagJoin2 w + 3, 3),
   (w 2, 2), (tagJoin3 w + 4, 4), (w 3, 3), (w 4, 2), (w 5, 1), (w 6, 0), (w 7, 0)]

def signedDepths (w : Fin 8 → Int) : List Int :=
  [w 6 - w 1 + w 0, w 0, w 1, (w 5 - w 2).natAbs,
    w 2, (w 4 - w 3).natAbs, w 3, w 4, w 5, w 6, w 7]

/-- The copies retained by the actual join instructions force the same witness
numbers to occur in their joins and later lookups. -/
theorem numeric_schedule {raws final : List Int}
    (h : NumericRun selectionProgram [] raws final) :
    ∃ w : Fin 8 → Int, raws = signedDepths w := by
  unfold selectionProgram at h
  cases h with
  | cons count step h =>
    obtain ⟨w0, w1, w6, rfl⟩ := List.length_eq_three.mp count
    simp [numericPrepare] at step
    obtain ⟨rfl, rfl⟩ := step
    cases h with
    | cons count step h =>
      have hf : _ := List.length_eq_zero_iff.mp count
      subst hf
      simp [numericPrepare] at step
      obtain ⟨rfl, rfl⟩ := step
      cases h with
      | cons count step h =>
        have hf : _ := List.length_eq_zero_iff.mp count
        subst hf
        simp [numericPrepare] at step
        obtain ⟨rfl, rfl⟩ := step
        cases h with
        | cons count step h =>
          obtain ⟨w2, w5, rfl⟩ := List.length_eq_two.mp count
          simp [numericPrepare] at step
          obtain ⟨rfl, rfl⟩ := step
          cases h with
          | cons count step h =>
            have hf : _ := List.length_eq_zero_iff.mp count
            subst hf
            simp [numericPrepare] at step
            obtain ⟨rfl, rfl⟩ := step
            cases h with
            | cons count step h =>
              obtain ⟨w3, w4, rfl⟩ := List.length_eq_two.mp count
              simp [numericPrepare] at step
              obtain ⟨rfl, rfl⟩ := step
              cases h with
              | cons count step h =>
                have hf : _ := List.length_eq_zero_iff.mp count
                subst hf
                simp [numericPrepare] at step
                obtain ⟨rfl, rfl⟩ := step
                cases h with
                | cons count step h =>
                  have hf : _ := List.length_eq_zero_iff.mp count
                  subst hf
                  simp [numericPrepare] at step
                  obtain ⟨rfl, rfl⟩ := step
                  cases h with
                  | cons count step h =>
                    have hf : _ := List.length_eq_zero_iff.mp count
                    subst hf
                    simp [numericPrepare] at step
                    obtain ⟨rfl, rfl⟩ := step
                    cases h with
                    | cons count step h =>
                      have hf : _ := List.length_eq_zero_iff.mp count
                      subst hf
                      simp [numericPrepare] at step
                      obtain ⟨rfl, rfl⟩ := step
                      cases h with
                      | cons count step h =>
                        obtain ⟨w7, rfl⟩ := List.length_eq_one_iff.mp count
                        simp [numericPrepare] at step
                        obtain ⟨rfl, rfl⟩ := step
                        cases h
                        exact ⟨![w0,w1,w2,w3,w4,w5,w6,w7], by simp [signedDepths]⟩

def selectedOrder (es : Fin 8 → Bytes) (ts : Fin 3 → Bytes) : List Bytes :=
  [ts 0, es 0, es 1, ts 1, es 2, ts 2, es 3, es 4, es 5, es 6, es 7]

def regroup : List Bytes × List Bytes → Option ((Fin 8 → Bytes) × (Fin 3 → Bytes) × List Bytes)
  | ([t0, e0, e1, t1, e2, t2, e3, e4, e5, e6, e7], rest) =>
      some (![e0, e1, e2, e3, e4, e5, e6, e7], ![t0, t1, t2], rest)
  | _ => none

theorem takeSigned_eq (pool : List Bytes) (d : Int) :
    takeSigned pool d = PQSB.takeAtIdx pool d := by
  unfold takeSigned Selection.takeAtDepth PQSB.takeAtIdx
  split <;> simp_all
  cases pool[d.toNat]? <;> rfl

set_option maxHeartbeats 2000000 in
/-- This equality checks the whole eleven-selection schedule, not sampled
depth vectors. It reuses the original model without changing its definition. -/
theorem regroup_poolRun (pool : List Bytes) (w : Fin 8 → Nat) :
    (poolRun pool (depthPlan w)).bind regroup = tagPoolRunDepth pool w := by
  simp (config := { maxSteps := 2000000 }) only [depthPlan, poolRun_cons_bind]
  simp (config := { maxSteps := 2000000 }) only [poolRun, Option.bind_some, regroup, takeSigned_eq, tagPoolRunDepth,
    tagDepth, tagAbove, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, Nat.cast_ofNat, Int.add_sub_cancel, Option.map_eq_bind]
  rfl

theorem regroup_selected (es : Fin 8 → Bytes) (ts : Fin 3 → Bytes) (rest : List Bytes) :
    regroup (selectedOrder es ts, rest) = some (es, ts, rest) := by
  have he : ![es 0, es 1, es 2, es 3, es 4, es 5, es 6, es 7] = es := by
    funext i; fin_cases i <;> rfl
  have ht : ![ts 0, ts 1, ts 2] = ts := by
    funext i; fin_cases i <;> rfl
  simp [regroup, selectedOrder, he, ht]

/-- Main trace-level bridge. Raw ROLLs may reach any stack item. Authentication
and the post-cleanup key check force precisely the existing depth-driven model.
No cryptographic hardness, hash injectivity, or witness depth clamp is assumed. -/
theorem guarded_tag_depth (pool rest bottom : List Bytes) (w : Fin 8 → Nat)
    (es : Fin 8 → Bytes) (ts : Fin 3 → Bytes) (key : Bytes)
    (hp : pool.length = 113) (hd : ∀ x ∈ pool, Digest x)
    (trace : RawRun pool (depthPlan w) (selectedOrder es ts) rest)
    (hhead : ((rest ++ bottom).drop 102).head? = some key) (hk : KeyLength key) :
    tagPoolRunDepth pool w = some (es, ts, rest) := by
  have hr := guarded_run_refines hp (by rfl : (depthPlan w).length = 11) trace hd hhead hk
  rw [← regroup_poolRun, hr, Option.bind_some, regroup_selected]

/-- On a duplicate-free commitment list, the implementation trace also gives
the entry-driven model with the same witness numbers and remaining pool. -/
theorem guarded_tag_pool (pool rest bottom : List Bytes) (w : Fin 8 → Nat)
    (es : Fin 8 → Bytes) (ts : Fin 3 → Bytes) (key : Bytes)
    (hp : pool.length = 113) (hd : ∀ x ∈ pool, Digest x) (hn : pool.Nodup)
    (trace : RawRun pool (depthPlan w) (selectedOrder es ts) rest)
    (hhead : ((rest ++ bottom).drop 102).head? = some key) (hk : KeyLength key) :
    tagPoolRun pool es ts = some (w, rest) :=
  tagPoolRun_of_depth hn (guarded_tag_depth pool rest bottom w es ts key hp hd trace hhead hk)

/-- Upgrade signed numeric transcripts to the natural witness numbers used by
upstream. Nonnegativity is obtained from successful ROLLs, not assumed. -/
theorem numeric_depth_plan {raws : List Int} {pool xs rest : List Bytes}
    (nr : NumericRun selectionProgram [] raws [])
    (trace : RawRun pool (raws.zip (abovePlan 0 selectionProgram)) xs rest) :
    ∃ w : Fin 8 → Nat, raws.zip (abovePlan 0 selectionProgram) = depthPlan w := by
  obtain ⟨w, rfl⟩ := numeric_schedule nr
  have hp : ∀ i, 0 ≤ w i := by
    intro i
    have hn := trace.nonnegative
    exact hn (w i, tagAbove i) (by fin_cases i <;> simp [signedDepths, selection_above, tagAbove])
  refine ⟨fun i => (w i).toNat, ?_⟩
  simp [signedDepths, selection_above, depthPlan, tagJoin1, tagJoin2, tagJoin3,
    Int.toNat_of_nonneg (hp 0), Int.toNat_of_nonneg (hp 1), Int.toNat_of_nonneg (hp 2),
    Int.toNat_of_nonneg (hp 3), Int.toNat_of_nonneg (hp 4), Int.toNat_of_nonneg (hp 5),
    Int.toNat_of_nonneg (hp 6), Int.toNat_of_nonneg (hp 7)]

/-- The implemented selection schedule, followed through the second signature
check, refines the original PQSB depth model with the same eleven selected
commitments. Neither pool-range nor an honest witness layout is a premise. -/
theorem implementation_to_tagPoolRunDepth
    {decode : Bytes → Int} {hash : Bool → Bytes → Bytes}
    {sig : SignatureSemantics} {limit : Nat} {pool witness out gated : Stack}
    {raws : List Int} {es : Fin 8 → Bytes} {ts : Fin 3 → Bytes}
    (execution : Execution decode hash selectionProgram (pool ++ witness) out raws (selectedOrder es ts))
    (accepted : FirstGate sig limit (out.drop 102) gated)
    (poolSize : pool.length = 113) (digests : ∀ b ∈ pool, Digest b)
    (hashSize : ∀ mode b, Digest (hash mode b)) :
    ∃ w rest, tagPoolRunDepth pool w = some (es, ts, rest) := by
  obtain ⟨nums, rest, bottom, hout, hlen, trace, numeric⟩ := execution.frame
    (top := []) selection_safe (by simp) (by omega) hashSize
  have hn : nums = [] := by simpa [selection_final] using hlen
  subst nums
  simp only [List.nil_append, List.map_nil] at hout numeric
  obtain ⟨w, hw⟩ := numeric_depth_plan numeric trace
  obtain ⟨key, hk, hkey⟩ := accepted.head_key
  rw [hout] at hk
  exact ⟨w, rest, guarded_tag_depth pool rest bottom w es ts key poolSize digests
    (hw ▸ trace) hk hkey⟩

/-- Duplicate-free original commitments give the existing entry-driven model. -/
theorem implementation_to_tagPoolRun
    {decode : Bytes → Int} {hash : Bool → Bytes → Bytes}
    {sig : SignatureSemantics} {limit : Nat} {pool witness out gated : Stack}
    {raws : List Int} {es : Fin 8 → Bytes} {ts : Fin 3 → Bytes}
    (execution : Execution decode hash selectionProgram (pool ++ witness) out raws (selectedOrder es ts))
    (accepted : FirstGate sig limit (out.drop 102) gated)
    (poolSize : pool.length = 113) (digests : ∀ b ∈ pool, Digest b)
    (distinct : pool.Nodup) (hashSize : ∀ mode b, Digest (hash mode b)) :
    ∃ w rest, tagPoolRun pool es ts = some (w, rest) := by
  obtain ⟨w, rest, h⟩ := implementation_to_tagPoolRunDepth execution accepted poolSize digests hashSize
  exact ⟨w, rest, tagPoolRun_of_depth distinct h⟩

end PQSBImprove.Selection

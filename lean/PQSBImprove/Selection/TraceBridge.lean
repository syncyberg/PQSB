/-
Refinement of authenticated, unrestricted stack removals to pool-only removals.
The trace interface allows below-pool selections; the continuation rules them out.
-/
module

public import PQSBImprove.Selection.PoolIsolation

@[expose] public section

namespace PQSBImprove.Selection

def takeSigned (pool : List Bytes) (depth : Int) : Option (Bytes × List Bytes) :=
  if 0 ≤ depth then takeAtDepth pool depth.toNat else none

/-- A successful variable ROLL followed by digest authentication. The stack
argument is unrestricted. `poolAfter` tracks which original occurrences remain;
it does not reject a below-pool ROLL. Fixed fetches between selections may change
the witness suffix but not the original pool. -/
structure RawSelection (pool : List Bytes) (raw : Int) (above : Nat)
    (selected : Bytes) (remaining : List Bytes) where
  numbers : List Bytes
  witness : List Bytes
  afterRoll : List Bytes
  number_count : numbers.length = above
  small_numbers : ∀ x ∈ numbers, Small x
  nonnegative : 0 ≤ raw
  rolled : RemoveAt raw.toNat (numbers ++ (pool ++ witness)) selected afterRoll
  authenticated : Digest selected
  poolAfter : remaining =
    if raw.toNat < above + pool.length then pool.eraseIdx (raw.toNat - above) else pool

theorem RawSelection.classify {pool rest : List Bytes} {raw : Int} {above : Nat}
    {selected : Bytes} (s : RawSelection pool raw above selected rest) :
    (takeSigned pool (raw - above) = some (selected, rest)) ∨ rest = pool := by
  obtain ⟨k, body, hk, hbody, _⟩ :=
    authenticated_remove_skips_numbers s.small_numbers s.authenticated s.rolled
  rw [s.number_count] at hk
  rcases removeAt_append hbody with ⟨pool', hp, _⟩ | ⟨j, bottom', hj, _, _⟩
  · have hlt : k < pool.length := by
      have hm := hp.erase.1
      exact List.getElem?_eq_some_iff.mp hm |>.1
    have heq : raw - (above : Int) = (k : Int) := by
      have hr := Int.toNat_of_nonneg s.nonnegative
      omega
    have hrest : rest = pool' := by
      rw [s.poolAfter, ite_eq_left (by omega)]
      simpa [hk] using hp.erase.2
    left
    rw [heq, hrest]
    simpa [takeSigned] using hp.takeAtDepth
  · right
    rw [s.poolAfter, ite_eq_right (by omega)]

theorem takeSigned_length {pool rest : List Bytes} {depth : Int} {x : Bytes}
    (h : takeSigned pool depth = some (x, rest)) : rest.length + 1 = pool.length := by
  unfold takeSigned at h
  split at h
  · exact (removeAt_of_takeAtDepth h).length
  · contradiction

theorem takeSigned_subset {pool rest : List Bytes} {depth : Int} {x : Bytes}
    (h : takeSigned pool depth = some (x, rest)) : ∀ y ∈ rest, y ∈ pool := by
  unfold takeSigned at h
  split at h
  · have hr := (removeAt_of_takeAtDepth h).erase.2
    rw [← hr]
    exact (List.eraseIdx_sublist _ _).subset
  · contradiction

inductive RawRun : List Bytes → List (Int × Nat) → List Bytes → List Bytes → Prop
  | nil (pool : List Bytes) : RawRun pool [] [] pool
  | cons {pool next rest : List Bytes} {raw : Int} {above : Nat}
      {depths : List (Int × Nat)} {x : Bytes} {xs : List Bytes}
      (step : RawSelection pool raw above x next) (tail : RawRun next depths xs rest) :
      RawRun pool ((raw, above) :: depths) (x :: xs) rest

/-- Reference execution that rejects every depth outside the pool. -/
def poolRun : List Bytes → List (Int × Nat) → Option (List Bytes × List Bytes)
  | pool, [] => some ([], pool)
  | pool, (raw, above) :: depths => do
    let (x, next) ← takeSigned pool (raw - above)
    let (xs, rest) ← poolRun next depths
    pure (x :: xs, rest)

theorem poolRun_cons_bind {α : Type} (pool : List Bytes) (raw : Int) (above : Nat)
    (ds : List (Int × Nat)) (f : List Bytes × List Bytes → Option α) :
    (poolRun pool ((raw, above) :: ds)).bind f =
      (takeSigned pool (raw - above)).bind (fun p =>
        (poolRun p.2 ds).bind fun q => f (p.1 :: q.1, q.2)) := by
  change ((takeSigned pool (raw - above)).bind (fun p =>
    (poolRun p.2 ds).bind fun q => some (p.1 :: q.1, q.2))).bind f = _
  simp only [Option.bind_assoc, Option.bind_some]

theorem RawRun.nonnegative {pool rest xs : List Bytes} {depths : List (Int × Nat)}
    (h : RawRun pool depths xs rest) : ∀ d ∈ depths, 0 ≤ d.1 := by
  induction h with
  | nil => simp
  | cons step tail ih =>
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact step.nonnegative
    · exact ih d hd

theorem RawRun.preserves_digests {pool rest xs : List Bytes} {depths : List (Int × Nat)}
    (h : RawRun pool depths xs rest) (hd : ∀ x ∈ pool, Digest x) :
    ∀ x ∈ rest, Digest x := by
  induction h with
  | nil => exact hd
  | cons step tail ih =>
    apply ih
    rcases step.classify with hit | miss
    · exact fun x hx => hd x (takeSigned_subset hit x hx)
    · simpa [miss] using hd

theorem RawRun.removes_at_most {pool rest xs : List Bytes} {depths : List (Int × Nat)}
    (h : RawRun pool depths xs rest) : pool.length ≤ rest.length + depths.length := by
  induction h with
  | nil => simp
  | cons step tail ih =>
    rcases step.classify with hit | miss
    · have hl := takeSigned_length hit
      simp only [List.length_cons]
      omega
    · subst miss
      simp only [List.length_cons]
      omega

/-- Removing as many originals as there are selections forces every raw step
to be a pool step. No range assumption is made on the raw witness depths. -/
theorem RawRun.refines {pool rest xs : List Bytes} {depths : List (Int × Nat)}
    (h : RawRun pool depths xs rest) (tight : rest.length + depths.length ≤ pool.length) :
    poolRun pool depths = some (xs, rest) := by
  induction h with
  | nil => rfl
  | cons step tail ih =>
    have bound := tail.removes_at_most
    rcases step.classify with hit | miss
    · have hl := takeSigned_length hit
      have ht : _ := ih (by simp only [List.length_cons] at tight; omega)
      simp [poolRun, hit, ht]
    · subst miss
      simp only [List.length_cons] at tight
      omega

/-- The two missing byte-length arguments together: an accepted post-cleanup
public key makes the unrestricted authenticated trace refine the pool model. -/
theorem guarded_run_refines {pool rest bottom xs : List Bytes}
    {depths : List (Int × Nat)} {key : Bytes}
    (hp : pool.length = 113) (hn : depths.length = 11)
    (h : RawRun pool depths xs rest) (hd : ∀ x ∈ pool, Digest x)
    (hhead : ((rest ++ bottom).drop 102).head? = some key) (hk : KeyLength key) :
    poolRun pool depths = some (xs, rest) := by
  have hle := cleanup_key_forces_pool_bound (h.preserves_digests hd) hhead hk
  exact h.refines (by omega)

end PQSBImprove.Selection

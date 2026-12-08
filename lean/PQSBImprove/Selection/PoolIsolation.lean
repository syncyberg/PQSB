/-
Byte-length and conservation arguments for the SegWit commitment selection prefix.
Original commitments are tracked as stack occurrences, not by distinct byte strings.
-/
module

public import Std
public import Lean.Elab.Tactic.Omega

@[expose] public section

namespace PQSBImprove.Selection

abbrev Bytes := List UInt8

def takeAtDepth {α : Type} (xs : List α) (n : Nat) : Option (α × List α) :=
  xs[n]?.map fun x => (x, xs.eraseIdx n)

/-- The length restriction enforced when a Script number is read. -/
def Small (b : Bytes) : Prop := b.length ≤ 4

/-- Both HASH160 and RIPEMD160 return exactly twenty bytes. -/
def Digest (b : Bytes) : Prop := b.length = 20

theorem small_ne_digest {a b : Bytes} (ha : Small a) (hb : Digest b) : a ≠ b := by
  intro h
  subst b
  unfold Small Digest at *
  omega

/-- A stack is written top first. This is the ordinary depth-indexed removal,
without a pool-range check. -/
inductive RemoveAt {α : Type} : Nat → List α → α → List α → Prop
  | zero (x : α) (xs : List α) : RemoveAt 0 (x :: xs) x xs
  | succ {n : Nat} {xs : List α} {x : α} {ys : List α} (a : α)
      (h : RemoveAt n xs x ys) : RemoveAt (n + 1) (a :: xs) x (a :: ys)

theorem RemoveAt.length {α : Type} {n : Nat} {xs ys : List α} {x : α}
    (h : RemoveAt n xs x ys) : ys.length + 1 = xs.length := by
  induction h with
  | zero => simp
  | succ a h ih => simp only [List.length_cons]; omega

theorem RemoveAt.mem {α : Type} {n : Nat} {xs ys : List α} {x : α}
    (h : RemoveAt n xs x ys) : x ∈ xs := by
  induction h with
  | zero => simp
  | succ a h ih => exact List.mem_cons_of_mem a ih

theorem RemoveAt.erase {α : Type} {n : Nat} {xs ys : List α} {x : α}
    (h : RemoveAt n xs x ys) : xs[n]? = some x ∧ xs.eraseIdx n = ys := by
  induction h with
  | zero => simp
  | succ a h ih => simpa using ih

theorem removeAt_of_takeAtDepth {α : Type} {xs ys : List α} {n : Nat} {x : α}
    (h : takeAtDepth xs n = some (x, ys)) : RemoveAt n xs x ys := by
  induction xs generalizing n ys with
  | nil => simp [takeAtDepth] at h
  | cons a xs ih =>
    cases n with
    | zero =>
      simp [takeAtDepth] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .zero _ _
    | succ n =>
      unfold takeAtDepth at h
      simp only [List.getElem?_cons_succ, List.eraseIdx_cons_succ] at h
      cases hx : xs[n]? with
      | none => simp [hx] at h
      | some z =>
        simp only [hx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .succ a (ih (by simp [takeAtDepth, hx]))

theorem RemoveAt.takeAtDepth {α : Type} {xs ys : List α} {n : Nat} {x : α}
    (h : RemoveAt n xs x ys) : takeAtDepth xs n = some (x, ys) := by
  simp [Selection.takeAtDepth, h.erase.1, h.erase.2]

/-- Splitting a genuine ROLL at a prefix does not assume that the selected item
belongs to either part. Both cases, including a below-pool selection, survive. -/
theorem removeAt_append {α : Type} {pre tail rest : List α} {n : Nat} {x : α}
    (h : RemoveAt n (pre ++ tail) x rest) :
    (∃ pre', RemoveAt n pre x pre' ∧ rest = pre' ++ tail) ∨
    (∃ k tail', n = pre.length + k ∧ RemoveAt k tail x tail' ∧ rest = pre ++ tail') := by
  induction pre generalizing n rest with
  | nil => exact Or.inr ⟨n, rest, by simp, h, rfl⟩
  | cons a pre ih =>
    cases h with
    | zero => exact Or.inl ⟨pre, .zero _ _, rfl⟩
    | succ _ h =>
      rcases ih h with ⟨pre', hp, rfl⟩ | ⟨k, tail', hn, ht, rfl⟩
      · exact Or.inl ⟨a :: pre', .succ a hp, rfl⟩
      · exact Or.inr ⟨k, tail', by simp only [List.length_cons]; omega, ht, rfl⟩

/-- An authenticated selection cannot consume a number above the pool. This is
derived from bytes, not imposed as an index clamp. -/
theorem authenticated_remove_skips_numbers {top body rest : List Bytes} {n : Nat} {x : Bytes}
    (htop : ∀ a ∈ top, Small a) (hx : Digest x)
    (h : RemoveAt n (top ++ body) x rest) :
    ∃ k body', n = top.length + k ∧ RemoveAt k body x body' ∧ rest = top ++ body' := by
  rcases removeAt_append h with ⟨top', ht, _⟩ | hbody
  · exact False.elim (small_ne_digest (htop x ht.mem) hx rfl)
  · exact hbody

/-- Successful selection may still remove a witness item below the originals.
This relation deliberately permits that case until the continuation is checked. -/
inductive PoolStep {α : Type} : List α → Bool → List α → Prop
  | hit {pool rest : List α} {n : Nat} {x : α}
      (removed : RemoveAt n pool x rest) : PoolStep pool true rest
  | miss (pool : List α) : PoolStep pool false pool

theorem PoolStep.length {α : Type} {pool rest : List α} {hit : Bool}
    (h : PoolStep pool hit rest) : rest.length + (if hit then 1 else 0) = pool.length := by
  cases h with
  | hit removed => exact removed.length
  | miss => simp

/-- Each successful ROLL-and-hash check removes an original or leaves the
original pool unchanged. The witness remainder is unrestricted. -/
theorem authenticated_remove_pool_step {top pool bottom rest : List Bytes} {n : Nat} {x : Bytes}
    (htop : ∀ a ∈ top, Small a) (hx : Digest x)
    (h : RemoveAt n (top ++ (pool ++ bottom)) x rest) :
    ∃ hit pool' bottom', PoolStep pool hit pool' ∧ rest = top ++ (pool' ++ bottom') := by
  obtain ⟨k, body', _, hbody, rfl⟩ := authenticated_remove_skips_numbers htop hx h
  rcases removeAt_append hbody with ⟨pool', hp, rfl⟩ | ⟨j, bottom', _, hb, rfl⟩
  · exact ⟨true, pool', bottom, .hit hp, rfl⟩
  · exact ⟨false, pool, bottom', .miss pool, rfl⟩

inductive PoolTrace {α : Type} : List α → List Bool → List α → Prop
  | nil (pool : List α) : PoolTrace pool [] pool
  | cons {pool next rest : List α} {hit : Bool} {hits : List Bool}
      (step : PoolStep pool hit next) (tail : PoolTrace next hits rest) :
      PoolTrace pool (hit :: hits) rest

theorem PoolTrace.length {α : Type} {pool rest : List α} {hits : List Bool}
    (h : PoolTrace pool hits rest) : rest.length + hits.count true = pool.length := by
  induction h with
  | nil => simp
  | @cons pool next rest hit hits step tail ih =>
    have hs := step.length
    cases hit <;> simp_all <;> omega

/-- The first ECDSA block's second CHECKSIGVERIFY uses the original top item
as its public key. Successful parsing therefore excludes a twenty-byte item. -/
def KeyLength (b : Bytes) : Prop := b.length = 33 ∨ b.length = 65

theorem digest_not_key {b : Bytes} (h : Digest b) : ¬ KeyLength b := by
  unfold Digest KeyLength at *
  omega

/-- If even one original survives the 102-item cleanup, a public-key length
check on the top item fails. The bottom witness is arbitrary. -/
theorem cleanup_key_forces_pool_bound {pool bottom : List Bytes} {drop : Nat} {key : Bytes}
    (hp : ∀ x ∈ pool, Digest x)
    (hhead : ((pool ++ bottom).drop drop).head? = some key) (hk : KeyLength key) :
    pool.length ≤ drop := by
  by_cases hlt : drop < pool.length
  · have hget : (pool ++ bottom)[drop]? = some key := by
      simpa only [List.head?_drop] using hhead
    rw [List.getElem?_append_left hlt] at hget
    have hm : key ∈ pool := List.mem_of_getElem? hget
    exact False.elim (digest_not_key (hp key hm) hk)
  · omega

/-- With 113 originals and exactly eleven variable selections, an accepted
post-cleanup key forces every selection to remove an original. -/
theorem eleven_hits_of_cleanup {pool rest bottom : List Bytes} {hits : List Bool} {key : Bytes}
    (hpool : pool.length = 113) (hcount : hits.length = 11)
    (trace : PoolTrace pool hits rest) (hd : ∀ x ∈ rest, Digest x)
    (hhead : ((rest ++ bottom).drop 102).head? = some key) (hk : KeyLength key) :
    hits = List.replicate 11 true := by
  have hle := cleanup_key_forces_pool_bound hd hhead hk
  have hlen := trace.length
  have hcountle := List.count_le_length (a := true) (l := hits)
  have heq : hits.count true = hits.length := by omega
  have hall : ∀ x ∈ hits, x = true := by
    exact fun x hx => (List.count_eq_length.mp heq x hx).symm
  have hrep : hits = List.replicate hits.length true := List.eq_replicate_iff.mpr ⟨rfl, hall⟩
  simpa [hcount] using hrep

end PQSBImprove.Selection

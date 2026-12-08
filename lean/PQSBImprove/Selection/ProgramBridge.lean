/- Fixed selection-block schedule and its unrestricted stack execution. -/
module
public import PQSBImprove.Selection.ScriptSemantics
@[expose] public section
namespace PQSBImprove.Selection

/-- Numeric reads are deterministic, accept nonminimal encodings if the decoder
permits them, and enforce the consensus four-byte operand bound. -/
def ReadNumber (decode : Bytes → Int) (b : Bytes) (n : Int) : Prop :=
  Small b ∧ decode b = n

inductive JoinKind | lookup | pair | triple deriving DecidableEq, Repr

structure Block where
  fetches : List Nat
  join : JoinKind
  pick : Bool
  authDepth : Nat
  deriving DecidableEq, Repr

/-- Exact 113-commitment AllBlCllllf / 422 selection schedule. -/
def selectionProgram : List Block :=
  [⟨[143,119,115], .triple, false, 155⟩,
   ⟨[], .lookup, true, 115⟩, ⟨[], .lookup, true, 117⟩,
   ⟨[134,120], .pair, false, 149⟩, ⟨[], .lookup, true, 120⟩,
   ⟨[127,123], .pair, false, 145⟩,
   ⟨[], .lookup, true, 123⟩, ⟨[], .lookup, true, 125⟩,
   ⟨[], .lookup, true, 127⟩, ⟨[], .lookup, true, 129⟩,
   ⟨[131], .lookup, true, 132⟩]

inductive Fetches : List Nat → Stack → Stack → Prop
  | nil (s : Stack) : Fetches [] s s
  | cons {d : Nat} {ds : List Nat} {s mid out : Stack}
      (step : fixedRoll d s = some mid) (tail : Fetches ds mid out) : Fetches (d :: ds) s out

def FetchSafe : Nat → List Nat → Prop
  | _, [] => True
  | above, d :: ds => above + 113 ≤ d ∧ FetchSafe (above + 1) ds

theorem Fetches.frame {ds : List Nat} {top pool bottom out : Stack}
    (h : Fetches ds (top ++ (pool ++ bottom)) out)
    (safe : FetchSafe top.length ds) (poolBound : pool.length ≤ 113) :
    ∃ fresh bottom', fresh.length = ds.length ∧ out = fresh ++ (top ++ (pool ++ bottom')) := by
  generalize he : top ++ (pool ++ bottom) = input at h
  induction h generalizing top bottom with
  | nil => exact ⟨[], bottom, rfl, he.symm⟩
  | @cons d ds input mid out step tail ih =>
    subst input
    obtain ⟨x, bottom', hm⟩ := fixedRoll_below
      (pre := top ++ pool) (d := d) (by simp only [List.length_append]; have := safe.1; omega)
      (by simpa [List.append_assoc] using step)
    obtain ⟨fresh, bottom'', hlen, hout⟩ := ih (top := x :: top) (bottom := bottom')
      (by simpa [List.length_cons] using safe.2) (by simpa [List.append_assoc] using hm.symm)
    refine ⟨fresh ++ [x], bottom'', by simp [hlen], ?_⟩
    simpa [List.append_assoc] using hout

/-- The join macros retain the operand copies. Omitting arithmetic-result size
failures is a sound overapproximation: it admits extra runs, never rejects one.
The raw ROLL argument remains signed and unrestricted. -/
inductive Prepare (decode : Bytes → Int) : JoinKind → Stack → Int → Stack → Prop
  | lookup {x : Bytes} {rest : Stack} {n : Int} (read : ReadNumber decode x n) :
      Prepare decode .lookup (x :: rest) n rest
  | pair {x y : Bytes} {rest : Stack} {a b : Int}
      (rx : ReadNumber decode x a) (ry : ReadNumber decode y b) :
      Prepare decode .pair (x :: y :: rest) (b - a).natAbs (x :: y :: rest)
  | triple {x y z : Bytes} {rest : Stack} {a b c : Int}
      (rx : ReadNumber decode x a) (ry : ReadNumber decode y b) (rz : ReadNumber decode z c) :
      Prepare decode .triple (x :: y :: z :: rest) (c - b + a) (x :: y :: z :: rest)

def numericPrepare : JoinKind → List Int → Option (Int × List Int)
  | .lookup, x :: xs => some (x, xs)
  | .pair, x :: y :: xs => some ((y - x).natAbs, x :: y :: xs)
  | .triple, x :: y :: z :: xs => some (z - y + x, x :: y :: z :: xs)
  | _, _ => none

/-- Only the numerical copies above the pool, with arbitrary newly fetched
numbers. This abstraction retains the aliases used by the three joins. -/
inductive NumericRun : List Block → List Int → List Int → List Int → Prop
  | nil (ns : List Int) : NumericRun [] ns [] ns
  | cons {b : Block} {bs : List Block} {ns fresh next final : List Int}
      {raw : Int} {raws : List Int}
      (count : fresh.length = b.fetches.length)
      (step : numericPrepare b.join (fresh ++ ns) = some (raw, next))
      (tail : NumericRun bs next raws final) : NumericRun (b :: bs) ns (raw :: raws) final

def preparedCount : JoinKind → Nat → Nat
  | .lookup, n => n - 1
  | _, n => n

def outputAbove (block : Block) (above : Nat) : Nat :=
  preparedCount block.join (above + block.fetches.length)

def BlockSafe (block : Block) (above : Nat) : Prop :=
  FetchSafe above block.fetches ∧
  (match block.join with
   | .lookup => 0 < above + block.fetches.length ∧ block.fetches.length ≤ 1
   | .pair => block.fetches.length = 2
   | .triple => block.fetches.length = 3) ∧
  (block.pick = false → 1 + outputAbove block above + 113 ≤ block.authDepth)

/-- Preparation changes only the numerical prefix. The proof derives the
four-byte invariant from the operands actually read by SUB / ABS / ROLL. -/
theorem Prepare.frame {decode : Bytes → Int} {kind : JoinKind} {raw : Int}
    {fresh top body out : Stack} (small : ∀ x ∈ top, Small x)
    (shape : match kind with
      | .lookup => 0 < top.length + fresh.length ∧ fresh.length ≤ 1
      | .pair => fresh.length = 2
      | .triple => fresh.length = 3)
    (h : Prepare decode kind (fresh ++ (top ++ body)) raw out) :
    ∃ nums, out = nums ++ body ∧ (∀ x ∈ nums, Small x) ∧
      nums.length = preparedCount kind (top.length + fresh.length) ∧
      numericPrepare kind ((fresh ++ top).map decode) = some (raw, nums.map decode) := by
  cases kind with
  | lookup =>
    simp only [preparedCount]
    cases fresh with
    | nil =>
      cases top with
      | nil => simp at shape
      | cons x top =>
        cases h with
        | lookup read =>
          exact ⟨top, rfl, fun x hx => small x (by simp [hx]), by simp, by simpa [numericPrepare] using read.2⟩
    | cons x fresh =>
      cases h with
      | lookup read =>
        have hf : fresh = [] := by
          have := shape.2
          simp only [List.length_cons] at this
          simpa using (show fresh.length = 0 by omega)
        subst fresh
        exact ⟨top, rfl, small, by simp, by simpa [numericPrepare] using read.2⟩
  | pair =>
    simp only [preparedCount]
    match fresh with
    | [x,y] =>
      cases h with
      | pair rx ry =>
        refine ⟨[x,y] ++ top, by simp, ?_, by simp, ?_⟩
        · intro z hz
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with (rfl | rfl) | hz
          · exact rx.1
          · exact ry.1
          · exact small z hz
        · simp [numericPrepare, rx.2, ry.2]
    | [] | [_] | _ :: _ :: _ :: _ => simp only [List.length_cons, List.length_nil] at shape; omega
  | triple =>
    simp only [preparedCount]
    match fresh with
    | [x,y,z] =>
      cases h with
      | triple rx ry rz =>
        refine ⟨[x,y,z] ++ top, by simp, ?_, by simp, ?_⟩
        · intro t ht
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with (rfl | rfl | rfl) | ht
          · exact rx.1
          · exact ry.1
          · exact rz.1
          · exact small t ht
        · simp [numericPrepare, rx.2, ry.2, rz.2]
    | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ => simp only [List.length_cons, List.length_nil] at shape; omega

/-- Each field is a stack operation, not a pool membership assumption. -/
structure BlockExecution (decode : Bytes → Int) (hash : Bool → Bytes → Bytes)
    (block : Block) (input output : Stack) (raw : Int) (selected : Bytes) where
  fetched : Stack
  prepared : Stack
  fetch : Fetches block.fetches input fetched
  prepare : Prepare decode block.join fetched raw prepared
  select : SelectExecution (hash block.pick) block.pick block.authDepth raw prepared output selected

theorem BlockExecution.frame {decode : Bytes → Int} {hash : Bool → Bytes → Bytes}
    {block : Block} {top pool bottom out : Stack} {raw : Int} {selected : Bytes}
    (h : BlockExecution decode hash block (top ++ (pool ++ bottom)) out raw selected)
    (safe : BlockSafe block top.length) (small : ∀ x ∈ top, Small x)
    (poolBound : pool.length ≤ 113) (hashSize : ∀ mode b, Digest (hash mode b)) :
    ∃ nums next bottom',
      Nonempty (RawSelection pool raw (outputAbove block top.length) selected next) ∧
      out = nums ++ (next ++ bottom') ∧ (∀ x ∈ nums, Small x) ∧
      nums.length = outputAbove block top.length ∧ next.length ≤ pool.length ∧
      ∃ fresh, fresh.length = block.fetches.length ∧
        numericPrepare block.join (fresh ++ top.map decode) = some (raw, nums.map decode) := by
  obtain ⟨fresh, bottom', hlen, hf⟩ := h.fetch.frame safe.1 poolBound
  have shape : _ := safe.2.1
  rw [← hlen] at shape
  obtain ⟨nums, hp, hs, hn, numeric⟩ := Prepare.frame small shape (hf ▸ h.prepare)
  have hn' : nums.length = outputAbove block top.length := by
    simpa only [outputAbove, hlen] using hn
  obtain ⟨next, bottom'', ⟨trace⟩, hout, hbound⟩ := SelectExecution.frame (hashSize block.pick) hs
    (by intro hm; have hb := safe.2.2 hm; rw [hn']; omega) (hp ▸ h.select)
  exact ⟨nums, next, bottom'', ⟨hn' ▸ trace⟩, hout, hs, hn', hbound, fresh.map decode, by simpa using hlen, by simpa using numeric⟩

def ProgramSafe : Nat → List Block → Prop
  | _, [] => True
  | above, b :: bs => BlockSafe b above ∧ ProgramSafe (outputAbove b above) bs

def abovePlan : Nat → List Block → List Nat
  | _, [] => []
  | above, b :: bs => outputAbove b above :: abovePlan (outputAbove b above) bs

def finalAbove : Nat → List Block → Nat
  | above, [] => above
  | above, b :: bs => finalAbove (outputAbove b above) bs

/-- The schedule certificate holds on bad paths too: it uses the conservative
upper bound 113 for every intermediate pool, not the honest pool sizes. -/
theorem selection_safe : ProgramSafe 0 selectionProgram := by
  simp [selectionProgram, ProgramSafe, BlockSafe, FetchSafe, outputAbove, preparedCount]

theorem selection_above : abovePlan 0 selectionProgram = [3,2,1,3,2,4,3,2,1,0,0] := rfl

theorem selection_final : finalAbove 0 selectionProgram = 0 := rfl

inductive Execution (decode : Bytes → Int) (hash : Bool → Bytes → Bytes) :
    List Block → Stack → Stack → List Int → List Bytes → Prop
  | nil (s : Stack) : Execution decode hash [] s s [] []
  | cons {b : Block} {bs : List Block} {input mid out : Stack}
      {raw : Int} {raws : List Int} {selected : Bytes} {xs : List Bytes}
      (step : BlockExecution decode hash b input mid raw selected)
      (tail : Execution decode hash bs mid out raws xs) :
      Execution decode hash (b :: bs) input out (raw :: raws) (selected :: xs)

theorem Execution.length {decode : Bytes → Int} {hash : Bool → Bytes → Bytes}
    {bs : List Block} {input out : Stack} {raws : List Int} {xs : List Bytes}
    (h : Execution decode hash bs input out raws xs) : raws.length = bs.length := by
  induction h with
  | nil => rfl
  | cons step tail ih => simp [ih]

theorem Execution.selected_length {decode : Bytes → Int} {hash : Bool → Bytes → Bytes}
    {bs : List Block} {input out : Stack} {raws : List Int} {xs : List Bytes}
    (h : Execution decode hash bs input out raws xs) : xs.length = bs.length := by
  induction h with
  | nil => rfl
  | cons step tail ih => simp [ih]

theorem Execution.frame {decode : Bytes → Int} {hash : Bool → Bytes → Bytes}
    {bs : List Block} {top pool bottom out : Stack} {raws : List Int} {xs : List Bytes}
    (h : Execution decode hash bs (top ++ (pool ++ bottom)) out raws xs)
    (safe : ProgramSafe top.length bs) (small : ∀ x ∈ top, Small x)
    (poolBound : pool.length ≤ 113) (hashSize : ∀ mode b, Digest (hash mode b)) :
    ∃ nums rest bottom', out = nums ++ (rest ++ bottom') ∧
      nums.length = finalAbove top.length bs ∧
      RawRun pool (raws.zip (abovePlan top.length bs)) xs rest ∧
      NumericRun bs (top.map decode) raws (nums.map decode) := by
  generalize he : top ++ (pool ++ bottom) = input at h
  induction h generalizing top pool bottom with
  | nil => exact ⟨top, pool, bottom, he.symm, rfl, .nil _, .nil _⟩
  | @cons b bs input mid out raw raws selected xs step tail ih =>
    subst input
    obtain ⟨nums, next, bottom', ⟨trace⟩, hm, hs, hn, hb, fresh, hf, hnum⟩ :=
      step.frame safe.1 small poolBound hashSize
    obtain ⟨nums', rest, bottom'', hout, hlen, hr, nr⟩ := ih
      (by simpa [hn] using safe.2) hs (by omega) hm.symm
    refine ⟨nums', rest, bottom'', hout, ?_, ?_, .cons hf hnum nr⟩
    · simpa [finalAbove, hn] using hlen
    · simp only [abovePlan, List.zip_cons_cons]
      exact .cons trace (by simpa [hn] using hr)

/-- Main stack-to-model refinement for the implemented 113/422 schedule. The
input witness is arbitrary, every ROLL is unrestricted, and pool isolation is
derived from hash lengths plus the actually executed first ECDSA gate. -/
theorem accepted_selection_refines {decode : Bytes → Int} {hash : Bool → Bytes → Bytes}
    {sig : SignatureSemantics} {limit : Nat} {pool witness out gated : Stack}
    {raws : List Int} {xs : List Bytes}
    (execution : Execution decode hash selectionProgram (pool ++ witness) out raws xs)
    (accepted : FirstGate sig limit (out.drop 102) gated)
    (poolSize : pool.length = 113) (digests : ∀ b ∈ pool, Digest b)
    (hashSize : ∀ mode b, Digest (hash mode b)) :
    ∃ rest, poolRun pool (raws.zip (abovePlan 0 selectionProgram)) = some (xs, rest) := by
  obtain ⟨nums, rest, bottom, hout, hlen, trace, _⟩ := execution.frame
    (top := []) selection_safe (by simp) (by omega) hashSize
  have hn : nums = [] := by simpa [selection_final] using hlen
  subst nums
  simp only [List.nil_append] at hout
  obtain ⟨key, hk, hkey⟩ := accepted.head_key
  rw [hout] at hk
  refine ⟨rest, guarded_run_refines poolSize ?_ trace digests hk hkey⟩
  rw [List.length_zip, execution.length]
  decide +kernel

end PQSBImprove.Selection

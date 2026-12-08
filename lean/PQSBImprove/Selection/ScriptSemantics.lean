/- A stack semantics for the instruction blocks used by the selection prefix.
Hashes and successful signature checks are abstracted only by their output/key
lengths. Numeric decoding remains a parameter; every read enforces four bytes. -/
module

public import PQSBImprove.Selection.TraceBridge

@[expose] public section
namespace PQSBImprove.Selection

abbrev Stack := List Bytes

/-- A fixed `<depth> OP_ROLL`, with no restriction to a witness frame. -/
def fixedRoll (depth : Nat) (stack : Stack) : Option Stack :=
  (takeAtDepth stack depth).map fun (x, rest) => x :: rest

theorem fixedRoll_iff {d : Nat} {s t : Stack} :
    fixedRoll d s = some t ↔ ∃ x rest, RemoveAt d s x rest ∧ t = x :: rest := by
  unfold fixedRoll
  constructor
  · intro h
    cases ht : takeAtDepth s d with
    | none => simp [ht] at h
    | some p =>
      obtain ⟨x, rest⟩ := p
      simp only [ht, Option.map_some, Option.some.injEq] at h
      exact ⟨x, rest, removeAt_of_takeAtDepth ht, h.symm⟩
  · rintro ⟨x, rest, h, rfl⟩
    simp [h.takeAtDepth]

/-- A fixed fetch below the protected prefix cannot remove an original
commitment, even after an earlier variable ROLL missed the pool. -/
theorem fixedRoll_below {pre bottom out : Stack} {d : Nat}
    (bound : pre.length ≤ d) (h : fixedRoll d (pre ++ bottom) = some out) :
    ∃ x bottom', out = x :: (pre ++ bottom') := by
  obtain ⟨x, rest, hr, rfl⟩ := fixedRoll_iff.mp h
  rcases removeAt_append hr with ⟨pre', hp, _⟩ | ⟨k, bottom', _, _, rfl⟩
  · have hlt := (List.getElem?_eq_some_iff.mp hp.erase.1).1
    omega
  · exact ⟨x, bottom', rfl⟩

/-- Authentication removes the selected item and a hash input. PICK leaves its
source in place; ROLL removes it. There is no pool-range check. -/
inductive Authenticate (hash : Bytes → Bytes) (pick : Bool) (depth : Nat) :
    Bytes → Stack → Stack → Prop
  | copy {selected input : Bytes} {rest : Stack}
      (mode : pick = true) (fetched : (selected :: rest)[depth]? = some input)
      (equal : hash input = selected) : Authenticate hash pick depth selected rest rest
  | move {selected input : Bytes} {rest after : Stack}
      (mode : pick = false) (fetched : RemoveAt depth (selected :: rest) input (selected :: after))
      (equal : hash input = selected) : Authenticate hash pick depth selected rest after

theorem Authenticate.digest {hash : Bytes → Bytes} {pick : Bool} {d : Nat}
    {selected : Bytes} {rest after : Stack} (hashSize : ∀ b, Digest (hash b))
    (h : Authenticate hash pick d selected rest after) : Digest selected := by
  cases h with
  | copy _ _ eq => simpa [← eq] using hashSize _
  | move _ _ eq => simpa [← eq] using hashSize _

/-- Authentication PICK may address any item, including the pool. -/
theorem Authenticate.frame {hash : Bytes → Bytes} {pick : Bool} {d : Nat}
    {selected : Bytes} {top pool bottom out : Stack}
    (bound : pick = false → 1 + top.length + pool.length ≤ d)
    (h : Authenticate hash pick d selected (top ++ (pool ++ bottom)) out) :
    ∃ bottom', out = top ++ (pool ++ bottom') := by
  cases h with
  | copy => exact ⟨bottom, rfl⟩
  | move mode fetched equal =>
    have hb := bound mode
    have hlen : (selected :: (top ++ pool)).length ≤ d := by simp; omega
    have hf : fixedRoll d ((selected :: (top ++ pool)) ++ bottom) =
        some (_ :: selected :: out) :=
      fixedRoll_iff.mpr ⟨_, _, by simpa [List.append_assoc] using fetched, rfl⟩
    obtain ⟨x, bottom', he⟩ := fixedRoll_below hlen hf
    simp only [List.cons_append, List.cons.injEq] at he
    exact ⟨bottom', by simpa [List.append_assoc] using he.2.2⟩

/-- One executed variable ROLL and its hash authentication, on the actual stack. -/
structure SelectExecution (hash : Bytes → Bytes) (pick : Bool) (depth : Nat)
    (raw : Int) (input output : Stack) (selected : Bytes) where
  nonnegative : 0 ≤ raw
  afterRoll : Stack
  rolled : RemoveAt raw.toNat input selected afterRoll
  checked : Authenticate hash pick depth selected afterRoll output

/-- Derive the trace interface from stack execution, including cases above and
below the original commitment pool. -/
theorem SelectExecution.frame {hash : Bytes → Bytes} {pick : Bool} {d : Nat}
    {raw : Int} {top pool bottom out : Stack} {selected : Bytes}
    (hashSize : ∀ b, Digest (hash b)) (small : ∀ b ∈ top, Small b)
    (bound : pick = false → 1 + top.length + pool.length ≤ d)
    (h : SelectExecution hash pick d raw (top ++ (pool ++ bottom)) out selected) :
    ∃ next bottom', Nonempty (RawSelection pool raw top.length selected next) ∧
      out = top ++ (next ++ bottom') ∧ next.length ≤ pool.length := by
  have hd := h.checked.digest hashSize
  obtain ⟨k, body, hn, hr, he⟩ := authenticated_remove_skips_numbers small hd h.rolled
  rcases removeAt_append hr with ⟨next, hit, he'⟩ | ⟨j, bottom', hj, miss, he'⟩
  · have hlen := hit.length
    have hlt := (List.getElem?_eq_some_iff.mp hit.erase.1).1
    have hc : h.afterRoll = top ++ (next ++ bottom) := by rw [he, he']
    obtain ⟨bottom', hout⟩ := Authenticate.frame (by intro hm; have hb := bound hm; omega)
      (hc ▸ h.checked)
    refine ⟨next, bottom', ?_, hout, by omega⟩
    exact ⟨⟨top, bottom, h.afterRoll, rfl, small, h.nonnegative, h.rolled, hd,
      by rw [ite_eq_left (by omega)]; simpa [hn] using hit.erase.2.symm⟩⟩
  · have hc : h.afterRoll = top ++ (pool ++ bottom') := by rw [he, he']
    obtain ⟨bottom'', hout⟩ := Authenticate.frame bound (hc ▸ h.checked)
    refine ⟨pool, bottom'', ?_, hout, Nat.le_refl _⟩
    exact ⟨⟨top, bottom, h.afterRoll, rfl, small, h.nonnegative, h.rolled, hd,
      by rw [ite_eq_right (by omega)]⟩⟩

structure SignatureSemantics where
  verify : Bytes → Bytes → Prop
  key_length : ∀ {sig pub}, verify sig pub → KeyLength pub

/-- Through the second CHECKSIGVERIFY of the first ECDSA block. The SIZE and
signature equations are retained, not replaced with a head-key premise. -/
inductive FirstGate (sig : SignatureSemantics) (limit : Nat) : Stack → Stack → Prop
  | checked (b opening a short : Bytes) (tail : Stack)
      (first : sig.verify opening a) (size : short.length = limit)
      (second : sig.verify short b) :
      FirstGate sig limit (b :: opening :: a :: short :: tail) (b :: opening :: a :: short :: tail)

theorem FirstGate.head_key {sig : SignatureSemantics} {limit : Nat} {input output : Stack}
    (h : FirstGate sig limit input output) :
    ∃ key, input.head? = some key ∧ KeyLength key := by
  cases h with
  | checked b opening a short tail first size second =>
    exact ⟨b, rfl, sig.key_length second⟩

end PQSBImprove.Selection

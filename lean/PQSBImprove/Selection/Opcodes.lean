/- Instruction-level semantics and refinement of the compiled selection blocks. -/
module
public import PQSBImprove.Selection.ProgramBridge
@[expose] public section
namespace PQSBImprove.Selection

/-- Interface to signed-magnitude Script numbers. The refinement needs only the
encoder/decoder round trip; all operand size checks occur in the step rules. -/
structure NumberCodec where
  decode : Bytes → Int
  encode : Int → Bytes
  roundtrip : ∀ n, decode (encode n) = n

inductive Op
  | push (n : Nat) | roll | pick | dup2 | dup3 | sub | abs
  | hash (mode : Bool) | equal | over | size | check | drop2
  deriving DecidableEq, Repr

inductive Step (codec : NumberCodec) (hash : Bool → Bytes → Bytes)
    (sig : SignatureSemantics) : Op → Stack → Stack → Prop
  | push (n : Nat) (s : Stack) : Step codec hash sig (.push n) s (codec.encode n :: s)
  | roll {arg x : Bytes} {s rest : Stack}
      (small : Small arg) (nonnegative : 0 ≤ codec.decode arg)
      (removed : RemoveAt (codec.decode arg).toNat s x rest) :
      Step codec hash sig .roll (arg :: s) (x :: rest)
  | pick {arg x : Bytes} {s : Stack}
      (small : Small arg) (nonnegative : 0 ≤ codec.decode arg)
      (got : s[(codec.decode arg).toNat]? = some x) :
      Step codec hash sig .pick (arg :: s) (x :: s)
  | dup2 (x y : Bytes) (s : Stack) :
      Step codec hash sig .dup2 (x :: y :: s) (x :: y :: x :: y :: s)
  | dup3 (x y z : Bytes) (s : Stack) :
      Step codec hash sig .dup3 (x :: y :: z :: s) (x :: y :: z :: x :: y :: z :: s)
  | sub {x y : Bytes} (s : Stack) (sx : Small x) (sy : Small y) :
      Step codec hash sig .sub (x :: y :: s) (codec.encode (codec.decode y - codec.decode x) :: s)
  | abs {x : Bytes} (s : Stack) (sx : Small x) :
      Step codec hash sig .abs (x :: s) (codec.encode (codec.decode x).natAbs :: s)
  | hash (mode : Bool) (x : Bytes) (s : Stack) :
      Step codec hash sig (.hash mode) (x :: s) (hash mode x :: s)
  | equal (x : Bytes) (s : Stack) : Step codec hash sig .equal (x :: x :: s) s
  | over (x y : Bytes) (s : Stack) : Step codec hash sig .over (x :: y :: s) (y :: x :: y :: s)
  | size (x : Bytes) (s : Stack) :
      Step codec hash sig .size (x :: s) (codec.encode x.length :: x :: s)
  | check {pub signature : Bytes} (s : Stack) (ok : sig.verify signature pub) :
      Step codec hash sig .check (pub :: signature :: s) s
  | drop2 (x y : Bytes) (s : Stack) : Step codec hash sig .drop2 (x :: y :: s) s

theorem Step.equal_shape {codec : NumberCodec} {hash : Bool → Bytes → Bytes}
    {sig : SignatureSemantics} {x y : Bytes} {s out : Stack}
    (h : Step codec hash sig .equal (x :: y :: s) out) : x = y ∧ out = s := by
  cases h
  exact ⟨rfl, rfl⟩

inductive Eval (codec : NumberCodec) (hash : Bool → Bytes → Bytes) (sig : SignatureSemantics) :
    List Op → Stack → Stack → Prop
  | nil (s : Stack) : Eval codec hash sig [] s s
  | cons {op : Op} {ops : List Op} {input mid out : Stack}
      (step : Step codec hash sig op input mid) (tail : Eval codec hash sig ops mid out) :
      Eval codec hash sig (op :: ops) input out

theorem Eval.append {codec : NumberCodec} {hash : Bool → Bytes → Bytes} {sig : SignatureSemantics}
    {as bs : List Op} {input out : Stack} (h : Eval codec hash sig (as ++ bs) input out) :
    ∃ mid, Eval codec hash sig as input mid ∧ Eval codec hash sig bs mid out := by
  induction as generalizing input with
  | nil => exact ⟨input, .nil _, h⟩
  | cons a as ih =>
    cases h with
    | cons step tail =>
      obtain ⟨mid, h₁, h₂⟩ := ih tail
      exact ⟨mid, .cons step h₁, h₂⟩

def fetchCode (ds : List Nat) : List Op := ds.flatMap fun d => [.push d, .roll]
def joinCode : JoinKind → List Op
  | .lookup => []
  | .pair => [.dup2, .sub, .abs]
  | .triple => [.dup3, .sub, .sub]
def authCode (pick : Bool) (d : Nat) : List Op :=
  [.push d, if pick then .pick else .roll, .hash pick, .equal]
def blockCode (b : Block) : List Op := fetchCode b.fetches ++ joinCode b.join ++ [.roll] ++ authCode b.pick b.authDepth

theorem Eval.fixed_fetch {codec : NumberCodec} {hash : Bool → Bytes → Bytes} {sig : SignatureSemantics}
    {d : Nat} {input out : Stack} (h : Eval codec hash sig [.push d, .roll] input out) :
    fixedRoll d input = some out := by
  cases h with
  | cons step tail =>
    cases step
    cases tail with
    | cons step tail =>
      cases step with
      | roll small nonnegative removed =>
        cases tail
        apply fixedRoll_iff.mpr
        exact ⟨_, _, by simpa [codec.roundtrip] using removed, rfl⟩

theorem Eval.fetches {codec : NumberCodec} {hash : Bool → Bytes → Bytes} {sig : SignatureSemantics}
    {ds : List Nat} {input out : Stack} (h : Eval codec hash sig (fetchCode ds) input out) :
    Fetches ds input out := by
  induction ds generalizing input with
  | nil => cases h; exact .nil _
  | cons d ds ih =>
    obtain ⟨mid, h₁, h₂⟩ := Eval.append (as := [.push d, .roll]) (bs := fetchCode ds) h
    exact .cons h₁.fixed_fetch (ih h₂)

/-- Successful primitive joins and their following ROLL read all retained
operands. Arithmetic overflow failures can only reduce the accepted language. -/
theorem Eval.prepare {codec : NumberCodec} {hash : Bool → Bytes → Bytes} {sig : SignatureSemantics}
    {kind : JoinKind} {input out : Stack} (h : Eval codec hash sig (joinCode kind ++ [.roll]) input out) :
    ∃ raw selected body rest, Prepare codec.decode kind input raw body ∧ 0 ≤ raw ∧
      RemoveAt raw.toNat body selected rest ∧ out = selected :: rest := by
  cases kind with
  | lookup =>
    cases h with
    | cons step tail =>
      cases step with
      | roll small nonnegative removed =>
        cases tail
        exact ⟨_, _, _, _, .lookup ⟨small, rfl⟩, nonnegative, removed, rfl⟩
  | pair =>
    cases h with
    | cons step tail =>
      cases step
      cases tail with
      | cons step tail =>
        cases step with
        | sub s sx sy =>
          cases tail with
          | cons step tail =>
            cases step
            cases tail with
            | cons step tail =>
              cases step with
              | roll small nonnegative removed =>
                cases tail
                refine ⟨_, _, _, _, .pair ⟨sx, rfl⟩ ⟨sy, rfl⟩, ?_, ?_, rfl⟩
                · simp
                · simpa [codec.roundtrip] using removed
  | triple =>
    cases h with
    | cons step tail =>
      cases step
      cases tail with
      | cons step tail =>
        cases step with
        | sub s sx sy =>
          cases tail with
          | cons step tail =>
            cases step with
            | sub s si sz =>
              cases tail with
              | cons step tail =>
                cases step with
                | roll small nonnegative removed =>
                  cases tail
                  refine ⟨_, _, _, _, .triple ⟨sx, rfl⟩ ⟨sy, rfl⟩ ⟨sz, rfl⟩, ?_, ?_, rfl⟩
                  · have hc (a b c : Int) : c - (b - a) = c - b + a := by omega
                    simpa [codec.roundtrip, hc] using nonnegative
                  · have hc (a b c : Int) : c - (b - a) = c - b + a := by omega
                    simpa [codec.roundtrip, hc] using removed


theorem Eval.authenticate {codec : NumberCodec} {hash : Bool → Bytes → Bytes}
    {sig : SignatureSemantics} {pick : Bool} {d : Nat} {selected : Bytes} {rest out : Stack}
    (positive : 0 < d) (h : Eval codec hash sig (authCode pick d) (selected :: rest) out) :
    Authenticate (hash pick) pick d selected rest out := by
  cases pick with
  | false =>
    cases h with
    | cons step tail =>
      cases step
      cases tail with
      | cons step tail =>
        cases step with
        | roll small nonnegative removed =>
          simp only [codec.roundtrip, Int.toNat_natCast] at removed
          cases d with
          | zero => omega
          | succ k =>
            cases removed with
            | succ _ removed =>
              cases tail with
              | cons step tail =>
                cases step
                cases tail with
                | cons step tail =>
                  cases step
                  cases tail
                  exact .move rfl (.succ _ removed) rfl
  | true =>
    cases h with
    | cons step tail =>
      cases step
      cases tail with
      | cons step tail =>
        cases step with
        | pick small nonnegative got =>
          simp only [codec.roundtrip, Int.toNat_natCast] at got
          cases tail with
          | cons step tail =>
            cases step
            cases tail with
            | cons step tail =>
              cases step
              cases tail
              exact .copy rfl got rfl

theorem Eval.block {codec : NumberCodec} {hash : Bool → Bytes → Bytes}
    {sig : SignatureSemantics} {b : Block} {input out : Stack}
    (positive : 0 < b.authDepth) (h : Eval codec hash sig (blockCode b) input out) :
    ∃ raw selected, Nonempty (BlockExecution codec.decode hash b input out raw selected) := by
  obtain ⟨fetched, hf, hrest⟩ := Eval.append (as := fetchCode b.fetches)
    (bs := (joinCode b.join ++ [.roll]) ++ authCode b.pick b.authDepth)
    (by simpa [blockCode, List.append_assoc] using h)
  obtain ⟨afterRoll, hp, ha⟩ := Eval.append hrest
  obtain ⟨raw, selected, body, rest, prep, nonneg, removed, rfl⟩ := hp.prepare
  exact ⟨raw, selected, ⟨⟨fetched, body, hf.fetches, prep,
    ⟨nonneg, rest, removed, ha.authenticate positive⟩⟩⟩⟩

def programCode (bs : List Block) : List Op := bs.flatMap blockCode

theorem Eval.program {codec : NumberCodec} {hash : Bool → Bytes → Bytes}
    {sig : SignatureSemantics} {bs : List Block} {input out : Stack}
    (positive : ∀ b ∈ bs, 0 < b.authDepth)
    (h : Eval codec hash sig (programCode bs) input out) :
    ∃ raws selected, Execution codec.decode hash bs input out raws selected := by
  induction bs generalizing input with
  | nil => cases h; exact ⟨[], [], .nil _⟩
  | cons b bs ih =>
    obtain ⟨mid, h₁, h₂⟩ := Eval.append (as := blockCode b) (bs := programCode bs) h
    obtain ⟨raw, selected, ⟨step⟩⟩ := h₁.block (positive b (by simp))
    obtain ⟨raws, xs, tail⟩ := ih (fun b hb => positive b (by simp [hb])) h₂
    exact ⟨raw :: raws, selected :: xs, .cons step tail⟩

def firstGateCode (limit : Nat) : List Op :=
  [.over, .push 3, .pick, .check, .push 3, .pick, .size, .push limit, .equal, .over, .check]

/-- The first two signature checks use duplicated items, leaving the input
stack intact. In particular the original head must be a parseable public key. -/
theorem Eval.firstGate {codec : NumberCodec} {hash : Bool → Bytes → Bytes}
    {sig : SignatureSemantics} {limit : Nat} {input out : Stack}
    (h : Eval codec hash sig (firstGateCode limit) input out) : FirstGate sig limit input out := by
  cases h with
  | cons step tail =>
    cases step with
    | over b opening rest =>
      cases tail with
      | cons step tail =>
        cases step
        cases tail with
        | cons step tail =>
          cases step with
          | pick small nonnegative got =>
            simp only [codec.roundtrip, Int.toNat_natCast, List.getElem?_cons_succ] at got
            cases rest with
            | nil => simp at got
            | cons a rest =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at got
              subst got
              cases tail with
              | cons step tail =>
                cases step with
                | check _ first =>
                  cases tail with
                  | cons step tail =>
                    cases step
                    cases tail with
                    | cons step tail =>
                      cases step with
                      | pick small nonnegative got =>
                        simp only [codec.roundtrip, Int.toNat_natCast, List.getElem?_cons_succ] at got
                        cases rest with
                        | nil => simp at got
                        | cons short rest =>
                          simp only [List.getElem?_cons_zero, Option.some.injEq] at got
                          subst got
                          cases tail with
                          | cons step tail =>
                            cases step
                            cases tail with
                            | cons step tail =>
                              cases step
                              cases tail with
                              | cons step tail =>
                                obtain ⟨eq, rfl⟩ := step.equal_shape
                                have hl : short.length = limit := by
                                  have he := congrArg codec.decode eq
                                  simp only [codec.roundtrip] at he
                                  omega
                                cases tail with
                                | cons step tail =>
                                  cases step
                                  cases tail with
                                  | cons step tail =>
                                    cases step with
                                    | check _ second =>
                                      cases tail
                                      exact FirstGate.checked _ _ _ _ _ first hl second

theorem Eval.cleanup {codec : NumberCodec} {hash : Bool → Bytes → Bytes}
    {sig : SignatureSemantics} {n : Nat} {input out : Stack}
    (h : Eval codec hash sig (List.replicate n .drop2) input out) : out = input.drop (2 * n) := by
  induction n generalizing input with
  | zero => cases h; simp
  | succ n ih =>
    cases h with
    | cons step tail =>
      cases step
      simpa only [Nat.mul_succ, Nat.add_succ, Nat.add_zero, List.drop_succ_cons] using ih tail

end PQSBImprove.Selection

/- Executable source-shaped signing orchestration for the fixed TagLock.
The ordinary public key is computed before nonce search. The actual returned
transaction state is then used for the first tag plan, its cap, the eight
integer item frames, finite RFC6979 signing, and final witness assembly.

The first plan's count is stored before item/signing failures, as in the
pinned TagLock.witness. Missing keys, exhausted search, malformed assignment,
missing/over-cap plans, item failures and exhausted finite signing return no
wire; no verifier is called by this constructor. This is mathematical finite
source control flow, not Python execution, solver correctness or termination. -/
import PQSBImprove.Generator.MutableSearchWitness

namespace PQSBImprove.Generator.SourceSigning
open Selection Encoding Curve Segwit KeyMaterial UniqueSigning Sighash

/-- Original-position decoding does not change signs or entry indices. -/
def assignment (candidates : List Candidate) : Option (Fin 8 → Candidate) :=
  if size : candidates.length = 8 then
    some (fun index => candidates[index.val]'(by omega))
  else none

theorem assignment_sound (candidates : List Candidate) (values : Fin 8 → Candidate)
    (returned : assignment candidates = some values) : candidates = List.ofFn values := by
  unfold assignment at returned
  split at returned
  next size =>
    cases Option.some.inj returned
    apply List.ext_getElem
    · simpa using size
    · intro index left right
      rw [List.getElem_ofFn]
  · contradiction

@[simp] theorem assignment_ofFn (values : Fin 8 → Candidate) :
    assignment (List.ofFn values) = some values := by
  simp only [assignment, List.length_ofFn, ↓reduceDIte, List.getElem_ofFn]

/-- Evaluate each position once, stopping at the first absent result. -/
def collect {Value : Type} : {count : Nat} → (Fin count → Option Value) → Option (Fin count → Value)
  | 0, _ => some Fin.elim0
  | _ + 1, calls => do
      let head ← calls 0
      let tail ← collect (fun index => calls index.succ)
      pure (Fin.cases head tail)

theorem collect_iff {Value : Type} {count : Nat} (calls : Fin count → Option Value)
    (values : Fin count → Value) : collect calls = some values ↔ ∀ index, calls index = some (values index) := by
  induction count with
  | zero =>
      have unique : values = Fin.elim0 := funext (fun index => Fin.elim0 index)
      subst values
      simp only [collect]
      exact ⟨fun _ index => Fin.elim0 index, fun _ => trivial⟩
  | succ count ih =>
      rw [collect]
      constructor
      · intro returned
        cases headEq : calls 0 with
        | none => simp only [headEq, bind, Option.bind_none] at returned; contradiction
        | some head =>
            cases tailEq : collect (fun index => calls index.succ) with
            | none => simp only [headEq, tailEq, bind, Option.bind] at returned; contradiction
            | some tail =>
                simp only [headEq, tailEq, bind, Option.bind, pure] at returned
                cases Option.some.inj returned
                intro index
                refine Fin.cases ?_ (fun later => ?_) index
                · exact headEq
                · exact (ih _ _).mp tailEq later
      · intro returned
        have tailEq := (ih (fun index => calls index.succ) (fun index => values index.succ)).mpr
          (fun index => returned index.succ)
        simp only [returned 0, tailEq, bind, Option.bind, pure]
        congr 1
        funext index
        exact Fin.cases rfl (fun _ => rfl) index

def frameCalls (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (context : Context) (first : Nat) (pub : Bytes) (values : Fin 8 → Candidate) : Fin 8 → Option Frame :=
  let words := SearchWitness.block Hash.hash256 context
    (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub
  fun index => SourceIntegerWitness.frame cells offsets
    (words index.succ).val (words index.castSucc).val (values index)

def message (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (context : Context) (first : Nat) (pub : Bytes) : Nat :=
  unsigned (digestBytes Hash.hash256 context
    (actualGateContext (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub 8) 1)

structure Signed where
  values : Fin 8 → Candidate
  frames : Fin 8 → Frame
  ordinary : Bytes
  wire : List Bytes

structure Assembly where
  left : Option Nat
  data : Option Signed

/-- Shared source witness control flow, with independent pure primitive
arguments. The first plan and its cap precede the frame/signing branches. -/
def construct (references : Fin 113 → ReferenceOpening) (script : Bytes)
    (calls : (Fin 8 → Candidate) → Fin 8 → Option Frame)
    (sign : Option (Bytes × Bytes)) (candidates : List Candidate) (oldLeft : Option Nat) : Assembly :=
  match assignment candidates with
  | none => ⟨oldLeft, none⟩
  | some values =>
    match TagPlanning.plan (fun index => (values index).2) 1 with
    | none => ⟨oldLeft, none⟩
    | some plan => ⟨some plan.count, if plan.count ≤ 1 then do
        let frames ← collect (calls values)
        let signed ← sign
        pure ⟨values, frames, signed.1,
          WitnessAssembly.wire (WitnessAssembly.bindOpenings references
            (fun index => (values index).2) frames) plan.solution.numbers
            (fun group => referenceTag (references (plan.solution.tags group))) signed.1 script⟩
      else none⟩

/-- This is the source witness body after a successful search. The duplicate
public key returned by the ordinary signer is not tested at runtime: it is
proved equal to the key computed before search. -/
def assemble (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (context : Context) (first : Nat) (pub : Bytes) (fuel secret : Nat)
    (candidates : List Candidate) (oldLeft : Option Nat) : Assembly :=
  construct (ReferenceKeys.references cells offsets)
    (fullBytes (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first pub)
    (frameCalls cells offsets context first pub)
    (SourceIntegerSign.bytes fuel secret (message cells offsets context first pub) 1) candidates oldLeft

abbrev SearchResult := VCVio.Algorithms.FirstSuccess.Result NonceSchedule.Attempt (List Candidate)

structure Execution where
  keyValue : Option PublicKey
  searched : Option SearchResult
  state : MutableNonceSearch.State
  witness : Assembly

/-- Source public-key computation precedes search. Exhaustion preserves
the actual mutable search state, including its possibly stale locktime. -/
def run (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (base : Context) (first : Nat) (strict : Fin 8) (limit : Option Nat)
    (fuel secret : Nat) (oldLeft : Option Nat) : Execution :=
  match SourceIntegerSign.publicKey secret with
  | none => ⟨none, none, .ofContext base, ⟨oldLeft, none⟩⟩
  | some keyValue =>
    let searched := MutableSearchWitness.search cells offsets Hash.hash256 base first keyValue.bytes strict limit
    match searched.1 with
    | .exhausted _ => ⟨some keyValue, some searched.1, searched.2, ⟨oldLeft, none⟩⟩
    | .success candidates _ _ =>
      ⟨some keyValue, some searched.1, searched.2,
        assemble cells offsets (searched.2.apply base) first keyValue.bytes fuel secret candidates oldLeft⟩

attribute [local irreducible] MutableSearchWitness.search SourceIntegerSign.bytes

theorem signed_public {fuel secret message : Nat} {ordinary pub : Bytes}
    (returned : SourceIntegerSign.bytes fuel secret message 1 = some (ordinary, pub)) :
    ∃ keyValue, SourceIntegerSign.publicKey secret = some keyValue ∧ pub = keyValue.bytes := by
  unfold SourceIntegerSign.bytes at returned
  cases numbersEq : SourceIntegerSign.scalars fuel secret message with
  | none => simp only [numbersEq, bind, Option.bind] at returned; contradiction
  | some numbers =>
      cases keyEq : SourceIntegerSign.publicKey secret with
      | none => simp only [numbersEq, keyEq, bind, Option.bind] at returned; contradiction
      | some keyValue =>
          simp only [numbersEq, keyEq, bind, Option.bind, pure] at returned
          exact ⟨keyValue, rfl, (Prod.mk.inj (Option.some.inj returned)).2.symm⟩

attribute [local irreducible] collect frameCalls message TagPlanning.plan
  WitnessAssembly.wire WitnessAssembly.bindOpenings

/-- Primitive success evidence for arbitrary source byte functions. -/
theorem construct_extracted (references : Fin 113 → ReferenceOpening) (script : Bytes)
    (calls : (Fin 8 → Candidate) → Fin 8 → Option Frame)
    (sign : Option (Bytes × Bytes)) (candidates : List Candidate) (oldLeft : Option Nat) (output : Signed)
    (returned : (construct references script calls sign candidates oldLeft).data = some output) :
    candidates = List.ofFn output.values ∧
    (∀ index, calls output.values index = some (output.frames index)) ∧
    (∃ pub, sign = some (output.ordinary, pub)) ∧
    let built := WitnessAssembly.build references (fun index => (output.values index).2)
      output.frames output.ordinary script oldLeft
    built.data = some output.wire ∧
      (construct references script calls sign candidates oldLeft).left = built.left := by
  unfold construct at returned
  cases decoded : assignment candidates with
  | none => simp only [decoded] at returned; contradiction
  | some values =>
      cases planned : TagPlanning.plan (fun index => (values index).2) 1 with
      | none => simp only [decoded, planned] at returned; contradiction
      | some plan =>
          simp only [decoded, planned] at returned
          split at returned
          next capped =>
            cases framesEq : collect (calls values) with
            | none => simp only [framesEq, bind, Option.bind] at returned; contradiction
            | some frames =>
                cases sign with
                | none => simp only [framesEq, bind, Option.bind] at returned; contradiction
                | some pair =>
                    simp only [framesEq, bind, Option.bind, pure] at returned
                    cases Option.some.inj returned
                    refine ⟨assignment_sound candidates values decoded, (collect_iff _ _).mp framesEq,
                      ⟨pair.2, rfl⟩, ?_, ?_⟩
                    · simp only [WitnessAssembly.build, planned, capped, ↓reduceIte]
                    · simp only [construct, decoded, planned, WitnessAssembly.build]
          next rejected => contradiction

/-- Every successful byte output records its actual source calls and the
same first-plan builder, including its left-state update. -/
theorem assemble_extracted (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (context : Context) (first : Nat) (keyValue : PublicKey) (fuel secret : Nat)
    (candidates : List Candidate) (oldLeft : Option Nat) (output : Signed)
    (key : SourceIntegerSign.publicKey secret = some keyValue)
    (returned : (assemble cells offsets context first keyValue.bytes fuel secret candidates oldLeft).data = some output) :
    candidates = List.ofFn output.values ∧
    (∀ index, frameCalls cells offsets context first keyValue.bytes output.values index = some (output.frames index)) ∧
    SourceIntegerSign.bytes fuel secret (message cells offsets context first keyValue.bytes) 1 =
      some (output.ordinary, keyValue.bytes) ∧
    let built := WitnessAssembly.build (ReferenceKeys.references cells offsets) (fun index => (output.values index).2)
      output.frames output.ordinary
      (fullBytes (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first keyValue.bytes) oldLeft
    built.data = some output.wire ∧
      (assemble cells offsets context first keyValue.bytes fuel secret candidates oldLeft).left = built.left := by
  obtain ⟨same, frames, ⟨pub, signed⟩, built, left⟩ := construct_extracted _ _ _ _ candidates oldLeft output returned
  obtain ⟨signerKey, returnedKey, samePub⟩ := signed_public signed
  have sameKey := Option.some.inj (key.symm.trans returnedKey)
  subst signerKey
  exact ⟨same, frames, by simpa only [samePub] using signed, built, left⟩

/-- One successful orchestration call, without supplied search/sign/frame
successes, exposes every exact call needed by the raw-spend theorem. -/
theorem success_extracted (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (base : Context) (first : Nat) (strict : Fin 8) (limit : Option Nat)
    (fuel secret : Nat) (oldLeft : Option Nat) (output : Signed)
    (returned : (run cells offsets base first strict limit fuel secret oldLeft).witness.data = some output) :
    ∃ (keyValue : PublicKey) (candidates : List Candidate) (number : Nat) (consumed : List NonceSchedule.Attempt),
      SourceIntegerSign.publicKey secret = some keyValue ∧
      (MutableSearchWitness.search cells offsets Hash.hash256 base first keyValue.bytes strict limit).1 =
        .success candidates number consumed ∧
      (run cells offsets base first strict limit fuel secret oldLeft).state.apply base =
        MutableSearchWitness.finalContext cells offsets Hash.hash256 base first keyValue.bytes strict limit ∧
      (assemble cells offsets
        (MutableSearchWitness.finalContext cells offsets Hash.hash256 base first keyValue.bytes strict limit)
        first keyValue.bytes fuel secret candidates oldLeft).data = some output := by
  unfold run at returned ⊢
  cases key : SourceIntegerSign.publicKey secret with
  | none => simp only [key] at returned; contradiction
  | some keyValue =>
      simp only [key] at returned ⊢
      cases searched : (MutableSearchWitness.search cells offsets Hash.hash256 base first keyValue.bytes strict limit).1 with
      | exhausted consumed => simp only [searched] at returned; contradiction
      | success candidates number consumed =>
          simp only [searched] at returned ⊢
          exact ⟨keyValue, candidates, number, consumed, rfl, searched, rfl, returned⟩

/-- An absent ordinary key does not start or mutate the nonce search. -/
theorem key_missing (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (base : Context) (first : Nat) (strict : Fin 8) (limit : Option Nat)
    (fuel secret : Nat) (oldLeft : Option Nat)
    (missing : SourceIntegerSign.publicKey secret = none) :
    run cells offsets base first strict limit fuel secret oldLeft =
      ⟨none, none, .ofContext base, ⟨oldLeft, none⟩⟩ := by
  simp only [run, missing]

/-- Exhaustion retains the returned mutable state and the old left value;
ordinary signing and witness assembly are not entered. -/
theorem search_exhausted (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (base : Context) (first : Nat) (strict : Fin 8) (limit : Option Nat)
    (fuel secret : Nat) (oldLeft : Option Nat) (keyValue : PublicKey)
    (consumed : List NonceSchedule.Attempt)
    (key : SourceIntegerSign.publicKey secret = some keyValue)
    (exhausted : (MutableSearchWitness.search cells offsets Hash.hash256 base first keyValue.bytes strict limit).1 =
      .exhausted consumed) :
    run cells offsets base first strict limit fuel secret oldLeft =
      ⟨some keyValue, some (.exhausted consumed),
        (MutableSearchWitness.search cells offsets Hash.hash256 base first keyValue.bytes strict limit).2,
        ⟨oldLeft, none⟩⟩ := by
  simp only [run, key, exhausted]

/-- The source's strictest position is exactly zero at all four fixed
levels; the generalized run also permits another lossless prefilter. -/
theorem strictest {first : Nat} (supported : first ∈ [55, 56, 57, 58]) (index : Fin 8) :
    gateLimit first 0 ≤ gateLimit first index := by
  have bounded := gateLimit_le supported 0
  simp only [gateLimit, Fin.val_zero, ↓reduceIte] at bounded ⊢
  split
  · exact Nat.le_refl _
  · exact bounded

def production (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (base : Context) (first : Nat) (limit : Option Nat)
    (fuel secret : Nat) (oldLeft : Option Nat) : Execution :=
  run cells offsets base first 0 limit fuel secret oldLeft

attribute [local irreducible] run assemble Transaction.verifyNative
  SigningSupport.choices SigningWordFibers.assignmentWords

/-- Checked source candidates and this actual assembly call supply all
forward-verification inputs, with the exact output wire retained. -/
theorem assembled_complete (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (context : Context) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (keyValue : PublicKey) (fuel secret : Nat) (oldLeft : Option Nat)
    (candidates : List Candidate) (output : Signed) (range : 0 < secret ∧ secret < scalarOrder)
    (key : SourceIntegerSign.publicKey secret = some keyValue)
    (checked : NonceSearch.checkedAttempt cells offsets (gateLimit first)
      (SearchWitness.block Hash.hash256 context
        (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first keyValue.bytes) = some candidates)
    (returned : (assemble cells offsets context first keyValue.bytes fuel secret candidates oldLeft).data = some output) :
    keyValue.bytes.length = 33 ∧
    (WitnessAssembly.build (ReferenceKeys.references cells offsets) (fun index => (output.values index).2)
      output.frames output.ordinary
      (fullBytes (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first keyValue.bytes)
      oldLeft).data = some output.wire ∧
    Transaction.verifyNative Hash.sha256
      (Curve.environment Hash.scriptHash Hash.hash256 context).backend.crypto []
      (Transaction.p2wsh Hash.sha256
        (fullBytes (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first keyValue.bytes))
      output.wire = true := by
  obtain ⟨same, frames, signed, built, _⟩ := assemble_extracted cells offsets context first keyValue fuel secret
    candidates oldLeft output key returned
  obtain ⟨values, layout, passed, _, _⟩ := SearchWitness.checked cells offsets (gateLimit first)
    (gateLimit_le supported) _ candidates checked
  have sameValues : values = output.values := List.ofFn_inj.mp (layout.symm.trans same)
  subst values
  simp only [message] at signed
  simp only [frameCalls, SearchWitness.block] at frames
  simp only [SearchWitness.block] at passed
  have actual := WitnessComplete.built cells offsets Hash.hash256 context supported output.values output.frames
    range signed passed frames oldLeft built
  obtain ⟨plan, planned, capped, poolPath, wire, scriptAccepts, bounded, keyLength, verified⟩ := actual
  exact ⟨keyLength, built, verified⟩

/-- The actual returned wire is accepted at the actual final transaction
context. Only supported limits and the source secret range are assumed in
addition to this one orchestration success; no intermediate call succeeds
by hypothesis, and the constructor itself never evaluates this verifier. -/
theorem complete (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (base : Context) {first : Nat} (supported : first ∈ [55, 56, 57, 58])
    (strict : Fin 8) (limit : Option Nat) (fuel secret : Nat) (oldLeft : Option Nat)
    (output : Signed) (range : 0 < secret ∧ secret < scalarOrder)
    (returned : (run cells offsets base first strict limit fuel secret oldLeft).witness.data = some output) :
    ∃ keyValue : PublicKey, SourceIntegerSign.publicKey secret = some keyValue ∧ keyValue.bytes.length = 33 ∧
      (WitnessAssembly.build (ReferenceKeys.references cells offsets) (fun index => (output.values index).2)
        output.frames output.ordinary
        (fullBytes (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first keyValue.bytes)
        oldLeft).data = some output.wire ∧
      Transaction.verifyNative Hash.sha256
        (Curve.environment Hash.scriptHash Hash.hash256
          ((run cells offsets base first strict limit fuel secret oldLeft).state.apply base)).backend.crypto []
        (Transaction.p2wsh Hash.sha256
          (fullBytes (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) first keyValue.bytes))
        output.wire = true := by
  obtain ⟨keyValue, candidates, number, consumed, key, searched, stateEq, assembled⟩ :=
    success_extracted cells offsets base first strict limit fuel secret oldLeft output returned
  obtain ⟨attempt, member, contextEq, checked⟩ := MutableSearchWitness.selected cells offsets Hash.hash256
    base first keyValue.bytes strict limit candidates number consumed searched
  rw [NonceSearch.preFilteredAttempt_eq cells offsets (gateLimit first) strict (gateLimit_le supported strict)] at checked
  obtain ⟨keyLength, built, verified⟩ := assembled_complete cells offsets _ supported keyValue fuel secret oldLeft
    candidates output range key checked assembled
  refine ⟨keyValue, key, keyLength, built, ?_⟩
  rw [stateEq]
  exact verified

end PQSBImprove.Generator.SourceSigning

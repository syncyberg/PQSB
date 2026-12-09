/- Executable signing after untrusted solver reports. The source public
key is computed first; the host mutates the exact integer nonce fields and
rechecks every report before the source witness body is entered. No solver
solution, cryptographic assertion, search order or coverage is trusted.

All host packing failures, rejected/exhausted reports and frame/signing
failures retain the actual nonce fields, visited report prefix and left
state. One successful result suffices for the exact returned witness's local
acceptance. Native parsing, subprocess/runtime execution, unbounded search
and RFC termination remain outside these finite mathematical semantics. -/
import PQSBImprove.Generator.SolverIngress
import PQSBImprove.Generator.SourceSigning

namespace PQSBImprove.Generator.SolverSigning
open Selection Encoding Curve Segwit KeyMaterial UniqueSigning Sighash

structure Execution where
  keyValue : Option PublicKey
  answer : Option SolverIngress.Answer
  fields : SolverIngress.Fields
  visited : List SolverIngress.Report
  witness : SourceSigning.Assembly

/-- The initial fields remain observable if no report is processed. The
host callback itself overwrites both nonce fields before recomputation. -/
def run (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (base : SolverIngress.Base) (first level : Nat)
    (reports : List SolverIngress.Report) (initial : SolverIngress.Fields)
    (fuel secret : Nat) (oldLeft : Option Nat) : Execution :=
  match SourceIntegerSign.publicKey secret with
  | none => ⟨none, none, initial, [], ⟨oldLeft, none⟩⟩
  | some keyValue =>
    let host := SolverIngress.run
      (SolverIngress.accept cells offsets Hash.hash256 base first level keyValue.bytes) reports initial
    let witness := match host.1 with
      | .ok (some (context, candidates)) =>
        SourceSigning.assemble cells offsets context level keyValue.bytes fuel secret candidates oldLeft
      | _ => ⟨oldLeft, none⟩
    ⟨some keyValue, some host.1, host.2.1, host.2.2, witness⟩

attribute [local irreducible] SourceIntegerSign.publicKey SourceSigning.assemble

/-- Key failure does not process a report or alter the source fields. -/
theorem key_missing (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (base : SolverIngress.Base) (first level : Nat)
    (reports : List SolverIngress.Report) (initial : SolverIngress.Fields)
    (fuel secret : Nat) (oldLeft : Option Nat)
    (missing : SourceIntegerSign.publicKey secret = none) :
    run cells offsets base first level reports initial fuel secret oldLeft =
      ⟨none, none, initial, [], ⟨oldLeft, none⟩⟩ := by
  simp only [run, missing]

/-- An invalid source uint32 pack is retained as that exact host failure,
with the writes and report prefix that preceded it. -/
theorem packing_failed (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (base : SolverIngress.Base) (first level : Nat)
    (reports : List SolverIngress.Report) (initial : SolverIngress.Fields)
    (fuel secret : Nat) (oldLeft : Option Nat) (keyValue : PublicKey)
    (failure : SolverIngress.Failure) (fields : SolverIngress.Fields) (visited : List SolverIngress.Report)
    (key : SourceIntegerSign.publicKey secret = some keyValue)
    (failed : SolverIngress.run
      (SolverIngress.accept cells offsets Hash.hash256 base first level keyValue.bytes) reports initial =
        (.error failure, fields, visited)) :
    run cells offsets base first level reports initial fuel secret oldLeft =
      ⟨some keyValue, some (.error failure), fields, visited, ⟨oldLeft, none⟩⟩ := by
  simp only [run, key, failed]

/-- Exhaustion is distinct from a packing error and leaves the actual
last mutation intact; no ordinary signing or witness assembly is attempted. -/
theorem reports_exhausted (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (base : SolverIngress.Base) (first level : Nat)
    (reports : List SolverIngress.Report) (initial : SolverIngress.Fields)
    (fuel secret : Nat) (oldLeft : Option Nat) (keyValue : PublicKey)
    (fields : SolverIngress.Fields) (visited : List SolverIngress.Report)
    (key : SourceIntegerSign.publicKey secret = some keyValue)
    (exhausted : SolverIngress.run
      (SolverIngress.accept cells offsets Hash.hash256 base first level keyValue.bytes) reports initial =
        (.ok none, fields, visited)) :
    run cells offsets base first level reports initial fuel secret oldLeft =
      ⟨some keyValue, some (.ok none), fields, visited, ⟨oldLeft, none⟩⟩ := by
  simp only [run, key, exhausted]

/-- A successful wire comes from an actual accepted host callback, and
the same context/candidates enter the source assembly call. -/
theorem success_extracted (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (base : SolverIngress.Base) (first level : Nat)
    (reports : List SolverIngress.Report) (initial : SolverIngress.Fields)
    (fuel secret : Nat) (oldLeft : Option Nat) (output : SourceSigning.Signed)
    (returned : (run cells offsets base first level reports initial fuel secret oldLeft).witness.data = some output) :
    ∃ (keyValue : PublicKey) (context : Context) (candidates : List Candidate),
      SourceIntegerSign.publicKey secret = some keyValue ∧
      SolverIngress.run (SolverIngress.accept cells offsets Hash.hash256 base first level keyValue.bytes) reports initial =
        (.ok (some (context, candidates)),
          (run cells offsets base first level reports initial fuel secret oldLeft).fields,
          (run cells offsets base first level reports initial fuel secret oldLeft).visited) ∧
      (SourceSigning.assemble cells offsets context level keyValue.bytes fuel secret candidates oldLeft).data = some output ∧
      (run cells offsets base first level reports initial fuel secret oldLeft).witness =
        SourceSigning.assemble cells offsets context level keyValue.bytes fuel secret candidates oldLeft := by
  unfold run at returned ⊢
  cases key : SourceIntegerSign.publicKey secret with
  | none => simp only [key] at returned; contradiction
  | some keyValue =>
      simp only [key] at returned ⊢
      generalize hostEq : SolverIngress.run
        (SolverIngress.accept cells offsets Hash.hash256 base first level keyValue.bytes) reports initial = host at returned ⊢
      rcases host with ⟨answer, fields, visited⟩
      cases answer with
      | error failure => contradiction
      | ok answer =>
          cases answer with
          | none => contradiction
          | some value =>
              rcases value with ⟨context, candidates⟩
              exact ⟨keyValue, context, candidates, rfl, hostEq, returned, rfl⟩

attribute [local irreducible] run Transaction.verifyNative

/-- Report provenance and exact original source writes are derived from
the successful wrapper output, without a trusted solver-result premise. -/
theorem accepted_report (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (base : SolverIngress.Base) (first level : Nat)
    (reports : List SolverIngress.Report) (initial : SolverIngress.Fields)
    (fuel secret : Nat) (oldLeft : Option Nat) (output : SourceSigning.Signed)
    (returned : (run cells offsets base first level reports initial fuel secret oldLeft).witness.data = some output) :
    ∃ (keyValue : PublicKey) (context : Context) (candidates : List Candidate)
      (before : List SolverIngress.Report) (selected : SolverIngress.Report) (after : List SolverIngress.Report),
      SourceIntegerSign.publicKey secret = some keyValue ∧
      reports = before ++ selected :: after ∧
      (run cells offsets base first level reports initial fuel secret oldLeft).visited = before ++ [selected] ∧
      (run cells offsets base first level reports initial fuel secret oldLeft).fields = SolverIngress.written first selected ∧
      (run cells offsets base first level reports initial fuel secret oldLeft).fields.Fits ∧
      context = (run cells offsets base first level reports initial fuel secret oldLeft).fields.context base ∧
      NonceSearch.checkedAttempt cells offsets (gateLimit level)
        (SearchWitness.block Hash.hash256 context
          (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) level keyValue.bytes) = some candidates ∧
      (SourceSigning.assemble cells offsets context level keyValue.bytes fuel secret candidates oldLeft).data = some output ∧
      (∀ earlier ∈ before, (SolverIngress.accept cells offsets Hash.hash256 base first level keyValue.bytes earlier).1 = .ok none) := by
  obtain ⟨keyValue, context, candidates, key, host, assembled, sameWitness⟩ :=
    success_extracted cells offsets base first level reports initial fuel secret oldLeft output returned
  obtain ⟨before, selected, after, listEq, visitsEq, stateEq, fits, contextEq, checked, rejected⟩ :=
    SolverIngress.reports_accepted cells offsets Hash.hash256 base first level keyValue.bytes reports initial
      context candidates _ _ host
  exact ⟨keyValue, context, candidates, before, selected, after, key, listEq, visitsEq, stateEq,
    fits, contextEq, checked, assembled, rejected⟩

/-- Exactly the returned wire passes local native verification at the
integer fields actually written by the accepted report. No caller supplies
candidate/frame/signing/build successes or acceptance. -/
theorem complete (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (base : SolverIngress.Base) (first : Nat) {level : Nat} (supported : level ∈ [55, 56, 57, 58])
    (reports : List SolverIngress.Report) (initial : SolverIngress.Fields)
    (fuel secret : Nat) (oldLeft : Option Nat) (output : SourceSigning.Signed)
    (range : 0 < secret ∧ secret < scalarOrder)
    (returned : (run cells offsets base first level reports initial fuel secret oldLeft).witness.data = some output) :
    ∃ keyValue : PublicKey, SourceIntegerSign.publicKey secret = some keyValue ∧ keyValue.bytes.length = 33 ∧
      (run cells offsets base first level reports initial fuel secret oldLeft).fields.Fits ∧
      (WitnessAssembly.build (ReferenceKeys.references cells offsets) (fun index => (output.values index).2)
        output.frames output.ordinary
        (fullBytes (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) level keyValue.bytes)
        oldLeft).data = some output.wire ∧
      Transaction.verifyNative Hash.sha256
        (Curve.environment Hash.scriptHash Hash.hash256
          ((run cells offsets base first level reports initial fuel secret oldLeft).fields.context base)).backend.crypto []
        (Transaction.p2wsh Hash.sha256
          (fullBytes (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) level keyValue.bytes))
        output.wire = true := by
  obtain ⟨keyValue, context, candidates, before, selected, after, key, _, _, _, fits, contextEq, checked, assembled, _⟩ :=
    accepted_report cells offsets base first level reports initial fuel secret oldLeft output returned
  obtain ⟨keyLength, built, native⟩ := SourceSigning.assembled_complete cells offsets context supported
    keyValue fuel secret oldLeft candidates output range key checked assembled
  exact ⟨keyValue, key, keyLength, fits, built, by simpa only [contextEq] using native⟩

end PQSBImprove.Generator.SolverSigning

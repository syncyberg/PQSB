/- Untrusted parsed report ingress for implementation-app/qsb2/solver.py
search.accept (340–345) and the first accepted HIT callback in _run_until.
The host recomputes try_tx and items_ok on the written transaction fields.
No solver result predicate, coverage, ordering or timing/count truth is
assumed. Decimal/dictionary parsing, subprocess control and Python runtime
remain separate. The finite report loop is not unbounded search termination. -/
import PQSBImprove.Generator.SolverSequence
import PQSBImprove.Generator.SearchWitness
import PQSBImprove.Generator.MutableNonceSearch
import PQSBImprove.Transaction.SourceSerialization

namespace PQSBImprove.Generator.SolverIngress
open Selection Encoding Sighash Segwit KeyMaterial UniqueSigning TransactionSearch

/-- Parsed JOB index and HIT b. Other report claims are not consulted by
source accept. These integers need not belong to a claimed nonce schedule. -/
structure Report where
  job : Int
  locktime : Int
  deriving DecidableEq, Repr

/-- Keep integer mutation even if a subsequent uint32 pack would fail. -/
structure Fields where
  sequence : Int
  locktime : Int
  deriving DecidableEq, Repr

/-- The production host changes input zero. The subtype prevents silently
substituting an arbitrary selected input for that literal source position. -/
abbrev Base := { context : Context // context.inputIndex.val = 0 }

def written (first : Nat) (report : Report) : Fields :=
  ⟨SolverSequence.sequence first report.job, report.locktime⟩

def Fields.Fits (fields : Fields) : Prop :=
  Transaction.SourceSerialization.Unsigned 4 fields.sequence ∧
    Transaction.SourceSerialization.Unsigned 4 fields.locktime

instance (fields : Fields) : Decidable fields.Fits := inferInstanceAs (Decidable (_ ∧ _))

def Fields.context (fields : Fields) (base : Base) : Context :=
  base.val.withNonce (Transaction.SourceSerialization.word32 fields.sequence)
    (Transaction.SourceSerialization.word32 fields.locktime)

/-- This total context constructor is used only after Fits by the actual
callback. On that branch no integer field is silently reduced or narrowed. -/
theorem exact_words (fields : Fields) (fits : fields.Fits) :
    (Transaction.SourceSerialization.word32 fields.sequence).toNat = fields.sequence.toNat ∧
      (Transaction.SourceSerialization.word32 fields.locktime).toNat = fields.locktime.toNat := by
  constructor
  · rw [Transaction.SourceSerialization.word32_value]
    unfold Transaction.SourceSerialization.residue
    rw [Int.emod_eq_of_lt fits.1.1 fits.1.2]
  · rw [Transaction.SourceSerialization.word32_value]
    unfold Transaction.SourceSerialization.residue
    rw [Int.emod_eq_of_lt fits.2.1 fits.2.2]

theorem context_fields (fields : Fields) (base : Base) (fits : fields.Fits) :
    (fields.context base).inputIndex.val = 0 ∧
      ((fields.context base).input.sequence.toNat : Int) = fields.sequence ∧
      ((fields.context base).tx.locktime.toNat : Int) = fields.locktime ∧
      (fields.context base).input.previous = base.val.input.previous ∧
      (fields.context base).amount = base.val.amount ∧
      (fields.context base).tx.outputs = base.val.tx.outputs ∧
      (fields.context base).tx.version = base.val.tx.version := by
  have words := exact_words fields fits
  refine ⟨base.property, ?_, ?_, Context.withNonce_outpoint _ _ _, rfl, rfl, rfl⟩
  · rw [Fields.context, Context.withNonce_sequence, words.1, Int.toNat_of_nonneg fits.1.1]
  · change ((Transaction.SourceSerialization.word32 fields.locktime).toNat : Int) = fields.locktime
    rw [words.2, Int.toNat_of_nonneg fits.2.1]

/-- The exact host guards after try_tx, including Python list truthiness. -/
def hostAttempt (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (lengths : Position → Nat) (block : NonceSearch.Block) : Option NonceSearch.Assignment :=
  (sourceTry cells offsets lengths (NonceSearch.digestWords block)).1.filter fun output =>
    !output.isEmpty && SourceItems.itemsOk (NonceSearch.digestAt block) (generated cells offsets) output

/-- A real try_tx result has eight entries, so the extra truthiness guard
is derived rather than dropped on an arbitrary solver-supplied assignment. -/
theorem hostAttempt_eq (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (lengths : Position → Nat) (block : NonceSearch.Block) :
    hostAttempt cells offsets lengths block = NonceSearch.checkedAttempt cells offsets lengths block := by
  cases tried : (sourceTry cells offsets lengths (NonceSearch.digestWords block)).1 with
  | none => simp only [hostAttempt, NonceSearch.checkedAttempt, tried, Option.filter_none]
  | some output =>
      have length := NonceSearch.sourceTry_length cells offsets lengths block output tried
      have nonempty : output ≠ [] := by intro empty; rw [empty] at length; cases length
      have notEmpty : (!output.isEmpty) = true := by cases output with
        | nil => exact False.elim (nonempty rfl)
        | cons head tail => rfl
      simp only [hostAttempt, NonceSearch.checkedAttempt, tried, Option.filter_some, notEmpty, Bool.true_and]

inductive Failure where
  /-- A source transaction uint32 pack would fail before a host solution. -/
  | nonceWidth
  deriving DecidableEq, Repr

abbrev Answer := Except Failure (Option (Context × NonceSearch.Assignment))

def accept (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (hash : Hash256) (base : Base) (first : Nat) (level : Nat) (pub : Bytes) (report : Report) : Answer × Fields :=
  let fields := written first report
  let answer := if fields.Fits then
      .ok ((hostAttempt cells offsets (gateLimit level)
        (SearchWitness.block hash (fields.context base)
          (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) level pub)).map
            (fun output => (fields.context base, output)))
    else .error .nonceWidth
  (answer, fields)

@[simp] theorem accept_written (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (hash : Hash256) (base : Base) (first level : Nat) (pub : Bytes) (report : Report) :
    (accept cells offsets hash base first level pub report).2 = written first report := rfl

/-- A host-accepted report proves exact finalized context and a newly
recomputed successful callback, with no solver correctness premise. -/
theorem accepted (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (hash : Hash256) (base : Base) (first level : Nat) (pub : Bytes) (report : Report)
    (context : Context) (output : NonceSearch.Assignment)
    (returned : (accept cells offsets hash base first level pub report).1 = .ok (some (context, output))) :
    (written first report).Fits ∧ context = (written first report).context base ∧
      NonceSearch.checkedAttempt cells offsets (gateLimit level)
        (SearchWitness.block hash context
          (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) level pub) = some output := by
  simp only [accept] at returned
  split at returned
  next fits =>
    have mapped := Except.ok.inj returned
    obtain ⟨actual, checked, same⟩ := Option.map_eq_some_iff.mp mapped
    obtain ⟨contextEq, rfl⟩ := Prod.mk.inj same
    refine ⟨fits, contextEq.symm, ?_⟩
    rw [contextEq] at checked
    simpa only [hostAttempt_eq] using checked
  next => cases returned

/-- The accepted output retains the literal host try_tx and items_ok
facts, not an externally reported solution or trusted digest. -/
theorem host_checks (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (hash : Hash256) (base : Base) (first level : Nat) (pub : Bytes) (report : Report)
    (context : Context) (output : NonceSearch.Assignment)
    (returned : (accept cells offsets hash base first level pub report).1 = .ok (some (context, output))) :
    let block := SearchWitness.block hash context
      (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) level pub
    (sourceTry cells offsets (gateLimit level) (NonceSearch.digestWords block)).1 = some output ∧
      SourceItems.itemsOk (NonceSearch.digestAt block) (generated cells offsets) output = true :=
  (NonceSearch.checkedAttempt_eq_some_iff _ _ _ _ _).mp
    (accepted cells offsets hash base first level pub report context output returned).2.2

/-- Reports may be arbitrary and repeated. Rejected reports retain their
actual writes; an accepted report or width failure stops this finite prefix. -/
def run (callback : Report → Answer × Fields) : List Report → Fields → Answer × Fields × List Report
  | [], state => (.ok none, state, [])
  | report :: rest, _ =>
      let current := callback report
      match current.1 with
      | .error failure => (.error failure, current.2, [report])
      | .ok (some result) => (.ok (some result), current.2, [report])
      | .ok none =>
          let later := run callback rest current.2
          (later.1, later.2.1, report :: later.2.2)

/-- Every returned result is the first accepted host callback in the exact
supplied report order. All earlier callbacks returned rejection, not failure. -/
theorem run_accepted (callback : Report → Answer × Fields) (reports : List Report) (initial : Fields)
    (result : Context × NonceSearch.Assignment) (state : Fields) (visited : List Report)
    (returned : run callback reports initial = (.ok (some result), state, visited)) :
    ∃ before report after, reports = before ++ report :: after ∧ visited = before ++ [report] ∧
      callback report = (.ok (some result), state) ∧
      ∀ earlier ∈ before, (callback earlier).1 = .ok none := by
  induction reports generalizing initial visited with
  | nil => cases returned
  | cons report rest ih =>
      simp only [run] at returned
      cases branch : (callback report).1 with
      | error failure => simp only [branch] at returned; cases returned
      | ok answer =>
          cases answer with
          | some actual =>
              simp only [branch] at returned
              obtain ⟨same, sameState, rfl⟩ := Prod.mk.inj returned |>.imp_left Except.ok.inj |>.imp_left Option.some.inj |>.imp_right Prod.mk.inj
              refine ⟨[], report, rest, rfl, rfl, ?_, by simp⟩
              apply Prod.ext
              · exact branch.trans (congrArg (fun value => Except.ok (some value)) same)
              · exact sameState
          | none =>
              simp only [branch] at returned
              generalize laterEq : run callback rest (callback report).2 = later at returned
              rcases later with ⟨answer, laterState, consumed⟩
              obtain ⟨same, sameState, sameVisits⟩ := Prod.mk.inj returned |>.imp_right Prod.mk.inj
              dsimp only at same sameState sameVisits
              subst answer laterState
              obtain ⟨before, selected, after, listEq, visitsEq, got, missed⟩ := ih _ _ laterEq
              refine ⟨report :: before, selected, after, by simp [listEq], ?_, got, ?_⟩
              · rw [← sameVisits, visitsEq]; rfl
              · intro earlier member
                rcases List.mem_cons.mp member with rfl | member
                · exact branch
                · exact missed earlier member

/-- The finite ingress stream's final successful fields and assignment are
those of an actual reported hit that passed host recomputation. Earlier hits
were actually rejected. No asserted report coverage or claimed tries is used. -/
theorem reports_accepted (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (hash : Hash256) (base : Base) (first level : Nat) (pub : Bytes)
    (reports : List Report) (initial : Fields) (context : Context) (output : NonceSearch.Assignment)
    (state : Fields) (visited : List Report)
    (returned : run (accept cells offsets hash base first level pub) reports initial =
      (.ok (some (context, output)), state, visited)) :
    ∃ before report after, reports = before ++ report :: after ∧ visited = before ++ [report] ∧
      state = written first report ∧ state.Fits ∧ context = state.context base ∧
      NonceSearch.checkedAttempt cells offsets (gateLimit level)
        (SearchWitness.block hash context
          (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) level pub) = some output ∧
      ∀ earlier ∈ before, (accept cells offsets hash base first level pub earlier).1 = .ok none := by
  obtain ⟨before, report, after, listEq, visitEq, callbackEq, rejected⟩ :=
    run_accepted _ reports initial (context, output) state visited returned
  have firstEq := congrArg Prod.fst callbackEq
  have secondEq := congrArg Prod.snd callbackEq
  have checked := accepted cells offsets hash base first level pub report context output firstEq
  have stateEq : state = written first report := secondEq.symm
  refine ⟨before, report, after, listEq, visitEq, stateEq, ?_, ?_, checked.2.2, rejected⟩
  · simpa only [stateEq] using checked.1
  · simpa only [stateEq] using checked.2.1

/-- Host recomputation and the existing source witness construction compose
without a solver solution/nonce-coverage assumption. -/
theorem complete (cells : Equiv.Perm Cell) (offsets : Cell → Offset)
    (hash : Hash256) (base : Base) (first : Nat) {level : Nat} (supported : level ∈ [55, 56, 57, 58])
    (pub : Bytes) (report : Report) (context : Context) (output : NonceSearch.Assignment) (oldLeft : Option Nat)
    (returned : (accept cells offsets hash base first level pub report).1 = .ok (some (context, output)))
    {fuel secret : Nat} {ordinary : Bytes} (range : 0 < secret ∧ secret < scalarOrder)
    (signed : SourceIntegerSign.bytes fuel secret
      (unsigned (digestBytes hash context
        (actualGateContext (referencePool Hash.scriptHash (ReferenceKeys.references cells offsets)) level pub 8) 1)) 1 =
      some (ordinary, pub)) :
    SearchWitness.Produced cells offsets hash context level pub ordinary oldLeft output :=
  SearchWitness.complete cells offsets hash context supported output oldLeft range signed
    (accepted cells offsets hash base first level pub report context output returned).2.2

end PQSBImprove.Generator.SolverIngress

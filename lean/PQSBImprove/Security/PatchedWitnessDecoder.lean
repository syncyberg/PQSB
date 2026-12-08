/- Decode an actual witness after a public nine-address SHA patch. The
public branch selection compares only witness opening bytes with those
known addresses. Ordinary outputs retain all decoded values; an overlapping
root produces its programmed value as a depth-one tag. The same allowed
requests and signing algorithm are retained, while final admissibility is
permissive, as permitted by the proved hash-chain bound. Equality with an
honest tag remains an explicit exception, not private branch-selection data. -/
import PQSBImprove.Security.PublicWitnessPrograms

noncomputable section
namespace PQSBImprove.Security.PatchedWitnessDecoder
open OracleComp OracleSpec Selection Segwit Transaction OracleSoundness
open TypedHashChain ByteOracleDomains Introspection.Malleable
open WitnessBaseReduction PublicWitnessPrograms

variable {bound : Nat}

abbrev Pair := (Fin 11 → Selections) × (Fin 11 → Values)

def modified (enough : 32 ≤ bound) (patch : Patch) (tables : FullTables bound) : FullTables bound :=
  (fun input => match choose enough patch (.inl input) with
    | none => tables.1 input
    | some gate => CanonicalBlocks.responseEquiv.symm (patch.words gate), tables.2)

def typed (tables : FullTables bound) : Tables := OracleDisclosure.tables (OraclePrimitives.algorithms tables)

theorem lift_modified (enough : 32 ≤ bound) (patch : Patch) (tables : FullTables bound) :
    liftFull (modified enough patch tables) = PublicWitnessPrograms.oracle enough patch (liftFull tables) := by
  funext query
  cases query with
  | inl input => cases found : choose enough patch (.inl input) <;>
      simp [modified, liftFull, PublicWitnessPrograms.oracle, found, reply]
  | inr input => exact (oracle_terminal enough patch (liftFull tables) input.1 input.2).symm

theorem root_value (enough : 520 ≤ bound) (patch : Patch) (tables : FullTables bound) (value : Item) :
    (typed (modified (by omega) patch tables)).1 value =
      match choose (by omega) patch (.inl (widen enough value)) with
      | none => (typed tables).1 value
      | some gate => CanonicalBlocks.responseEquiv.symm (patch.words gate) := by
  simp only [typed, OracleDisclosure.tables, OraclePrimitives.algorithms,
    dite_eq_left ((bytes_bound value).trans enough), modified, widen]

theorem terminal_value (enough : 32 ≤ bound) (patch : Patch) (tables : FullTables bound) :
    (typed (modified enough patch tables)).2 = (typed tables).2 := rfl

def overlap (enough : 520 ≤ bound) (patch : Patch) (witness : Stack) : Option (Fin 8 × Fin 9) :=
  (List.finRange 8).findSome? (fun index =>
    (choose (by omega) patch (.inl (widen enough (WitnessPayloadDecoder.opening witness index)))).map
      (fun gate => (index, gate)))

theorem overlap_some (enough : 520 ≤ bound) (patch : Patch) (witness : Stack) (index : Fin 8) (gate : Fin 9)
    (selected : overlap enough patch witness = some (index, gate)) :
    choose (by omega) patch (.inl (widen enough (WitnessPayloadDecoder.opening witness index))) = some gate := by
  obtain ⟨found, _, same⟩ := List.exists_of_findSome?_eq_some selected
  obtain ⟨chosen, chosenAt, pairEq⟩ := Option.map_eq_some_iff.mp same
  have parts := Prod.mk.inj pairEq
  rcases parts with ⟨rfl, rfl⟩
  exact chosenAt

theorem overlap_none (enough : 520 ≤ bound) (patch : Patch) (witness : Stack)
    (absent : overlap enough patch witness = none) (index : Fin 8) :
    choose (by omega) patch (.inl (widen enough (WitnessPayloadDecoder.opening witness index))) = none := by
  have selected := List.findSome?_eq_none_iff.mp absent index (List.mem_finRange index)
  exact Option.map_eq_none_iff.mp selected

/-- Exact overlap data: the actual bounded witness opening is the chosen
32-byte patch address. No reference opening is an input to this test. -/
theorem overlap_bytes (enough : 520 ≤ bound) (patch : Patch) (witness : Stack) (index : Fin 8) (gate : Fin 9)
    (selected : overlap enough patch witness = some (index, gate)) :
    bytes (WitnessPayloadDecoder.opening witness index) = List.ofFn (patch.addresses gate) := by
  have address := choose_some (by omega) patch _ gate (overlap_some enough patch witness index gate selected)
  exact congrArg bytes (Sum.inl.inj address)

def emit (enough : 520 ≤ bound) (patch : Patch) (witness : Stack) (payload : OracleDisclosure.Payload) : Pair :=
  match overlap enough patch witness with
  | none => (payload.selections, payload.values)
  | some (index, gate) =>
    (fun _ => (payload.openingIndices index, 1), fun _ => .inr (reply patch gate))

def decode (enough : 520 ≤ bound) (patch : Patch) (tables : FullTables bound)
    (output : WitnessBaseReduction.Output) : Pair :=
  emit enough patch output.witness
    (WitnessPayloadDecoder.decode (OraclePrimitives.algorithms (modified (by omega) patch tables)) output.pool output.witness)

/-- This program computes the patched decoder through public intercepted
replies, then makes the same public overlap choice. -/
def program (enough : 520 ≤ bound) (patch : Patch) (output : WitnessBaseReduction.Output) :
    OracleComp (SharedBaseQueries.RawSpec bound) Pair :=
  emit enough patch output.witness <$>
    execute (by omega) patch (WitnessPayloadDecoder.program output.pool output.witness)

theorem program_eval (enough : 520 ≤ bound) (patch : Patch) (tables : FullTables bound)
    (output : WitnessBaseReduction.Output) :
    evalWithAnswerFn (QueryImpl.ofFn (liftFull tables)) (program enough patch output) = decode enough patch tables output := by
  rw [program, evalWithAnswerFn_map, execute_eval, ← lift_modified,
    WitnessPayloadDecoder.program_eval enough]
  rfl

theorem program_bound (enough : 520 ≤ bound) (patch : Patch) (output : WitnessBaseReduction.Output) :
    IsTotalQueryBound (program enough patch output) 19 :=
  (isQueryBound_map_iff _ _ _ _ _).mpr
    (execute_bound (by omega) patch _ 19 (WitnessPayloadDecoder.program_bound output.pool output.witness))

/-- Only final admissibility changes. All actual requests retain the exact
same allow/abort/sign semantics. -/
def base (secrets : ProbComp (Fin 113 → Item)) :=
  HashChain.scheme (X := Item) (V := Item) (N := 113) (d := 1) (t := 11)
    secrets ChainAdapter.allowed (fun _ => true) (by decide : 0 < 11)

theorem base_sign (secrets : ProbComp (Fin 113 → Item)) :
    (base secrets).sign = (OracleDisclosure.scheme secrets).sign := rfl

theorem base_allowed (secrets : ProbComp (Fin 113 → Item)) :
    (base secrets).allowed = (OracleDisclosure.scheme secrets).allowed := rfl

/-- An overlapping checked root supplies a valid original-oracle tag.
The intermediate value and commitment index are both public decoder outputs. -/
theorem overlap_check (enough : 520 ≤ bound) (patch : Patch) (tables : FullTables bound)
    (output : WitnessBaseReduction.Output) (index : Fin 8) (gate : Fin 9)
    (selected : overlap enough patch output.witness = some (index, gate))
    (checked : (typed (modified (by omega) patch tables)).2
      (embedMiddle ((typed (modified (by omega) patch tables)).1 (WitnessPayloadDecoder.opening output.witness index))) =
      output.pool ((WitnessPayloadDecoder.decode (OraclePrimitives.algorithms (modified (by omega) patch tables))
        output.pool output.witness).openingIndices index)) :
    (typed tables).2 (reply patch gate) =
      output.pool ((WitnessPayloadDecoder.decode (OraclePrimitives.algorithms (modified (by omega) patch tables))
        output.pool output.witness).openingIndices index) := by
  rw [root_value enough, overlap_some enough patch output.witness index gate selected] at checked
  exact checked

/-- A valid actual patched witness always gives a valid original-oracle
output for the permissive scheme, in both public branches. -/
theorem verified (enough : 520 ≤ bound) (patch : Patch) (tables : FullTables bound)
    (output : WitnessBaseReduction.Output) (unique : Function.Injective output.pool)
    (context : Sighash.Context) (first : Nat) (pub : Bytes)
    (bounded : WitnessPayloadDecoder.Bounded output.witness) (trace : WitnessTrace)
    (valid : trace.Valid ((OraclePrimitives.algorithms (modified (by omega) patch tables)).environment context)
      output.pool first pub output.witness) (secrets : ProbComp (Fin 113 → Item)) :
    (base secrets).verify (liftTable (typed tables)) (fun index => embedTerminal (output.pool index))
      (decode enough patch tables output).1 (decode enough patch tables output).2 = true := by
  let payload := WitnessPayloadDecoder.decode (OraclePrimitives.algorithms (modified (by omega) patch tables))
    output.pool output.witness
  have openingValues : payload.openingItems = WitnessPayloadDecoder.opening output.witness := rfl
  have checked := WitnessPayloadDecoder.verified _ output.pool unique context first pub output.witness bounded trace valid secrets
  have checks := (HashChain.verify_iff _ _ _ _ _ _ _ _).mp checked |>.2
  have parts := (OracleDisclosure.forall_components payload (fun entry value =>
    HashChain.checkOpening (liftTable (typed (modified (by omega) patch tables)))
      (fun index => embedTerminal (output.pool index)) entry value = true)).mp checks
  rw [base, HashChain.verify_iff]
  refine ⟨rfl, ?_⟩
  cases selected : overlap enough patch output.witness with
  | none =>
    simp only [decode, emit, selected]
    change ∀ position, HashChain.checkOpening (liftTable (typed tables))
      (fun index => embedTerminal (output.pool index)) (payload.selections position) (payload.values position) = true
    apply (OracleDisclosure.forall_components payload (fun entry value =>
      HashChain.checkOpening (liftTable (typed tables))
        (fun index => embedTerminal (output.pool index)) entry value = true)).mpr
    constructor
    · intro index
      have checked := parts.1 index
      rw [checkOpening_root, openingValues, root_value enough,
        overlap_none enough patch output.witness selected index, terminal_value] at checked
      rw [checkOpening_root, openingValues]
      exact checked
    · intro index
      have checked := parts.2 index
      rw [checkOpening_tag, decide_eq_true_eq, terminal_value] at checked
      rw [checkOpening_tag, decide_eq_true_eq]
      exact checked
  | some chosen =>
    rcases chosen with ⟨index, gate⟩
    simp only [decode, emit, selected]
    change ∀ position : Fin 11, HashChain.checkOpening (liftTable (typed tables))
      (fun index => embedTerminal (output.pool index)) (payload.openingIndices index, 1) (.inr (reply patch gate)) = true
    intro position
    rw [checkOpening_tag, decide_eq_true_eq]
    apply overlap_check enough patch tables output index gate selected
    have checked := parts.1 index
    exact of_decide_eq_true (by simpa only [checkOpening_root, openingValues] using checked)

/-- Honest generated roots are outside the patched32byte domain. The
premise concerns honest roots only, never arbitrary forged opening bytes. -/
theorem root_unchanged (enough : 520 ≤ bound) (patch : Patch) (tables : FullTables bound)
    (value : Item) (outside : (bytes value).length ≠ 32) :
    (typed (modified (by omega) patch tables)).1 value = (typed tables).1 value := by
  rw [root_value enough]
  have absent := (choose_none (by omega) patch (.inl (widen enough value))).mpr (fun gate same => by
    have length := congrArg (fun input : BoundedBytes bound => (bytes input).length) (Sum.inl.inj same)
    exact outside (by simpa using length))
  rw [absent]

theorem honest_values (enough : 520 ≤ bound) (patch : Patch) (tables : FullTables bound)
    (roots : Fin 113 → Item) (outside : ∀ index, (bytes (roots index)).length ≠ 32)
    (index : Fin 113) (depth : Fin 2) :
    HashChain.honestVal (liftTable (typed (modified (by omega) patch tables))) roots index depth =
      HashChain.honestVal (liftTable (typed tables)) roots index depth := by
  fin_cases depth
  · rfl
  · exact congrArg (fun value : Middle => (Sum.inr (embedMiddle value) : Values))
      (root_unchanged enough patch tables _ (outside index))

/-- Actual honest prior replies suffice to transport a forward derivation.
There is no assumption about unrelated oracle cells. -/
theorem derivable_transport {N count : Nat} (left right : UpstreamTable) (roots : Fin N → Item)
    (prior : Requests (HashChain.Sel N 1) Values count)
    (honest : DerivableIndices.HonestRequests left roots prior)
    (same : ∀ index depth, HashChain.honestVal left roots index depth = HashChain.honestVal right roots index depth)
    (depth : Fin 2) (value : Values) (derived : HashChain.Derivable' left prior depth value) :
    HashChain.Derivable' right prior depth value := by
  obtain ⟨position, entry, source, answered, earlier, target⟩ :=
    DerivableIndices.derivable_honest_source honest derived
  have replied := honest position entry source answered
  have answered' : prior position = some ((entry.1, entry.2), HashChain.honestVal right roots entry.1 entry.2) := by
    rw [answered, replied, same]
  rw [target, same]
  exact HashChain.Derivable'_of_honest answered' earlier

def EqualTag (enough : 520 ≤ bound) (patch : Patch) (tables : FullTables bound)
    (output : WitnessBaseReduction.Output) (roots : Fin 113 → Item) : Prop :=
  ∃ index gate honest, overlap enough patch output.witness = some (index, gate) ∧
    CanonicalBlocks.responseEquiv.symm (patch.words gate) = (typed tables).1 (roots honest)

/-- The only exception is the actual selected programmed word equalling
an honest tag. Branch selection itself never tests this private equality. -/
theorem nonderivable_or_equalTag (enough : 520 ≤ bound) (patch : Patch) (tables : FullTables bound)
    (output : WitnessBaseReduction.Output) (roots : Fin 113 → Item)
    (outside : ∀ index, (bytes (roots index)).length ≠ 32) (prior : Transcript)
    (honest : DerivableIndices.HonestRequests (liftTable (typed tables)) roots prior)
    (notDerived : ¬ (WitnessPayloadDecoder.decode
      (OraclePrimitives.algorithms (modified (by omega) patch tables)) output.pool output.witness).Derivable
        (OraclePrimitives.algorithms (modified (by omega) patch tables)) prior) :
    (¬ ∀ position, HashChain.Derivable' (liftTable (typed tables)) prior
      ((decode enough patch tables output).1 position).2 ((decode enough patch tables output).2 position)) ∨
      EqualTag enough patch tables output roots := by
  classical
  by_cases derived : ∀ position, HashChain.Derivable' (liftTable (typed tables)) prior
      ((decode enough patch tables output).1 position).2 ((decode enough patch tables output).2 position)
  · right
    cases selected : overlap enough patch output.witness with
    | none =>
      exfalso
      apply notDerived
      intro position
      apply derivable_transport (liftTable (typed tables))
        (liftTable (typed (modified (by omega) patch tables))) roots prior honest
        (fun index depth => (honest_values enough patch tables roots outside index depth).symm)
      simpa only [decode, emit, selected] using derived position
    | some value =>
      rcases value with ⟨index, gate⟩
      have known : HashChain.Derivable' (liftTable (typed tables)) prior 1 (.inr (reply patch gate)) := by
        simpa only [decode, emit, selected] using derived 0
      obtain ⟨position, entry, source, answered, earlier, valueEq⟩ :=
        DerivableIndices.derivable_honest_source honest known
      rw [honestVal_one] at valueEq
      exact ⟨index, gate, entry.1, selected, embedMiddle_injective (Sum.inr.inj valueEq)⟩
  · exact Or.inl derived

/-- A complete actual validity/nonderivability witness becomes an original
base forgery or the concrete overlap/tag-equality branch. -/
theorem accepted_or_equalTag (enough : 520 ≤ bound) (patch : Patch) (tables : FullTables bound)
    (output : WitnessBaseReduction.Output) (unique : Function.Injective output.pool)
    (context : Sighash.Context) (first : Nat) (pub : Bytes)
    (bounded : WitnessPayloadDecoder.Bounded output.witness) (trace : WitnessTrace)
    (valid : trace.Valid ((OraclePrimitives.algorithms (modified (by omega) patch tables)).environment context)
      output.pool first pub output.witness) (secrets : ProbComp (Fin 113 → Item))
    (roots : Fin 113 → Item) (outside : ∀ index, (bytes (roots index)).length ≠ 32)
    (prior : Transcript) (honest : DerivableIndices.HonestRequests (liftTable (typed tables)) roots prior)
    (notDerived : ∃ payload : OracleDisclosure.Payload, payload.Matches trace output.witness ∧
      ¬ payload.Derivable (OraclePrimitives.algorithms (modified (by omega) patch tables)) prior) :
    ((base secrets).verify (liftTable (typed tables)) (fun index => embedTerminal (output.pool index))
        (decode enough patch tables output).1 (decode enough patch tables output).2 = true ∧
      decode enough patch tables output ∉ (base secrets).mall (liftTable (typed tables))
        (fun index => embedTerminal (output.pool index)) prior) ∨
      EqualTag enough patch tables output roots := by
  have decoded := WitnessPayloadDecoder.decoded_nonderivable _ output.pool unique context first pub
    output.witness bounded trace valid prior notDerived
  rcases nonderivable_or_equalTag enough patch tables output roots outside prior honest decoded with fresh | exception
  · left
    refine ⟨verified enough patch tables output unique context first pub bounded trace valid secrets, ?_⟩
    intro member
    exact fresh ((HashChain.mem_mall_iff _ _ _ _ _ _ _ _ _).mp member).2
  · exact Or.inr exception

/-- Concrete data for the exceptional branch: actual opening address,
programmed SHA reply, and equal honest first-hash reply. A later actual
receipt theorem can turn these into a same-log SHA collision. -/
theorem equalTag_data (enough : 520 ≤ bound) (patch : Patch) (tables : FullTables bound)
    (output : WitnessBaseReduction.Output) (roots : Fin 113 → Item)
    (exception : EqualTag enough patch tables output roots) :
    ∃ index gate honest,
      overlap enough patch output.witness = some (index, gate) ∧
      bytes (WitnessPayloadDecoder.opening output.witness index) = List.ofFn (patch.addresses gate) ∧
      (typed (modified (by omega) patch tables)).1 (WitnessPayloadDecoder.opening output.witness index) =
        CanonicalBlocks.responseEquiv.symm (patch.words gate) ∧
      CanonicalBlocks.responseEquiv.symm (patch.words gate) = (typed tables).1 (roots honest) := by
  obtain ⟨index, gate, honest, selected, equal⟩ := exception
  refine ⟨index, gate, honest, selected, overlap_bytes enough patch output.witness index gate selected, ?_, equal⟩
  rw [root_value enough, overlap_some enough patch output.witness index gate selected]

end PQSBImprove.Security.PatchedWitnessDecoder

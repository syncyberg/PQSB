/- Execute the literal two-level hash-chain verification and derivability
tests as shared-byte oracle programs. The classifier belongs to the honest
game interpreter, after the public adversary returns. Wrong value variants,
request aborts and arbitrary prior transcripts remain explicit. -/
import PQSBImprove.Security.HonestRequestSuffix

noncomputable section
namespace PQSBImprove.Security.BaseClassifier
open OracleComp OracleSpec Introspection.Malleable
open TypedHashChain ByteOracleDomains WitnessBaseReduction

variable {bound : Nat}

def terminal (enough : 520 ≤ bound) (input : UpstreamInput) :
    OracleComp (SharedBaseQueries.RawSpec bound) Item :=
  match input with
  | .inl root => do
      let middle ← (SharedBaseQueries.RawSpec bound).query (.inl (widen enough root))
      (SharedBaseQueries.RawSpec bound).query (.inr (0, widen enough middle))
  | .inr (_, middle) => (SharedBaseQueries.RawSpec bound).query (.inr (0, widen enough middle))

theorem terminal_eval (enough : 520 ≤ bound) (oracle : FullInput bound → Item) (input : UpstreamInput) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (terminal enough input) =
      HashChain.evalIn (FullSourceSimulation.restrict enough oracle) input := by
  cases input with
  | inl root => rfl
  | inr pair => rcases pair with ⟨depth, middle⟩; fin_cases depth; rfl

def opening (enough : 520 ≤ bound) (publicKey : Fin 113 → Item)
    (entry : Selections) (value : Values) : OracleComp (SharedBaseQueries.RawSpec bound) Bool :=
  match HashChain.Val.toIn entry.2 value with
  | none => pure false
  | some input => (fun result => decide (result = publicKey entry.1)) <$> terminal enough input

theorem opening_eval (enough : 520 ≤ bound) (oracle : FullInput bound → Item)
    (publicKey : Fin 113 → Item) (entry : Selections) (value : Values) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (opening enough publicKey entry value) =
      HashChain.checkOpening (FullSourceSimulation.restrict enough oracle) publicKey entry value := by
  unfold opening HashChain.checkOpening
  cases HashChain.Val.toIn entry.2 value <;>
    simp only [evalWithAnswerFn_pure, evalWithAnswerFn_map, terminal_eval]

/-- At depth one the only nontrivial forward walk hashes a root once. -/
def walk (enough : 520 ≤ bound) (input : UpstreamInput) (level : Fin 2)
    (_forward : input.level ≤ level) : OracleComp (SharedBaseQueries.RawSpec bound) UpstreamInput :=
  if input.level = level then pure input else
    match input with
    | .inl root => (fun value => .inr (0, value)) <$>
        liftM ((SharedBaseQueries.RawSpec bound).query (.inl (widen enough root)))
    | .inr _ => pure input

theorem walk_eval (enough : 520 ≤ bound) (oracle : FullInput bound → Item)
    (input : UpstreamInput) (level : Fin 2) (forward : input.level ≤ level) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (walk enough input level forward) =
      HashChain.walkIn (FullSourceSimulation.restrict enough oracle) input level forward := by
  cases input with
  | inl root =>
    fin_cases level <;>
      simp [walk, HashChain.walkIn, HashChain.In.level, HashChain.hashTo,
        FullSourceSimulation.restrict, FullSourceSimulation.query]
  | inr pair =>
    rcases pair with ⟨depth, middle⟩
    fin_cases depth
    fin_cases level
    · simp [HashChain.In.level] at forward
    · simp [walk, HashChain.walkIn, HashChain.In.level]

def row (enough : 520 ≤ bound) (prior : Option (Selections × Values))
    (level : Fin 2) (value : Values) : OracleComp (SharedBaseQueries.RawSpec bound) Bool :=
  match prior with
  | none => pure false
  | some (entry, source) =>
    match HashChain.Val.toIn entry.2 source, HashChain.Val.toIn level value with
    | some fromInput, some toInput =>
      if forward : fromInput.level ≤ level then
        (fun result => decide (result = toInput)) <$> walk enough fromInput level forward
      else pure false
    | _, _ => pure false

def rowValue (oracle : UpstreamTable) (prior : Option (Selections × Values))
    (level : Fin 2) (value : Values) : Bool :=
  match prior with
  | none => false
  | some (entry, source) =>
    match HashChain.Val.toIn entry.2 source, HashChain.Val.toIn level value with
    | some fromInput, some toInput =>
      if forward : fromInput.level ≤ level then decide (HashChain.walkIn oracle fromInput level forward = toInput)
      else false
    | _, _ => false

theorem row_eval (enough : 520 ≤ bound) (oracle : FullInput bound → Item)
    (prior : Option (Selections × Values)) (level : Fin 2) (value : Values) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (row enough prior level value) =
      rowValue (FullSourceSimulation.restrict enough oracle) prior level value := by
  cases prior with
  | none => rfl
  | some pair =>
    rcases pair with ⟨entry, source⟩
    cases sourceAt : HashChain.Val.toIn entry.2 source with
    | none => simp only [row, rowValue, sourceAt, evalWithAnswerFn_pure]
    | some fromInput =>
      cases targetAt : HashChain.Val.toIn level value with
      | none => simp only [row, rowValue, sourceAt, targetAt, evalWithAnswerFn_pure]
      | some toInput =>
        simp only [row, rowValue, sourceAt, targetAt]
        by_cases forward : fromInput.level ≤ level
        · simp only [forward, dite_true, evalWithAnswerFn_map, walk_eval]
        · simp only [forward, dite_false, evalWithAnswerFn_pure]

def derivable (enough : 520 ≤ bound) (prior : Transcript) (level : Fin 2) (value : Values) :
    OracleComp (SharedBaseQueries.RawSpec bound) Bool := do
  let answers ← Fin.mOfFn 11 (fun position => row enough (prior position) level value)
  pure ((List.finRange 11).any answers)

theorem derivable_eval (enough : 520 ≤ bound) (oracle : FullInput bound → Item)
    (prior : Transcript) (level : Fin 2) (value : Values) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (derivable enough prior level value) =
      HashChain.isDerivable (FullSourceSimulation.restrict enough oracle) prior level value := by
  simp only [derivable, evalWithAnswerFn_bind, evalWithAnswerFn_fin_mOfFn, row_eval,
    evalWithAnswerFn_pure]
  unfold HashChain.isDerivable
  congr 1
  funext position
  cases prior position with
  | none => rfl
  | some pair =>
    rcases pair with ⟨entry, source⟩
    simp only [rowValue]
    cases HashChain.Val.toIn entry.2 source <;> cases HashChain.Val.toIn level value <;> rfl

/-- The complete final predicate executes every opening test and every
actual request-row derivability test, retaining the literal abort branch. -/
def program (enough : 520 ≤ bound) (result : HonestRequestGame.Result) :
    OracleComp (SharedBaseQueries.RawSpec bound) Bool :=
  match result.2 with
  | none => pure false
  | some (selections, values, prior) => do
    let verified ← Fin.mOfFn 11 (fun position => opening enough result.1.2 (selections position) (values position))
    let derived ← Fin.mOfFn 11 (fun position => derivable enough prior (selections position).2 (values position))
    pure (decide (∀ position, verified position = true) && !decide (∀ position, derived position = true))

def accepted (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (oracle : FullInput bound → Item) (result : HonestRequestGame.Result) : Prop :=
  match result.2 with
  | none => False
  | some (selections, values, prior) =>
      (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).verify oracle result.1.2 selections values = true ∧
        (selections, values) ∉ (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).mall oracle result.1.2 prior

theorem program_eval (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (oracle : FullInput bound → Item) (result : HonestRequestGame.Result) :
    evalWithAnswerFn (QueryImpl.ofFn oracle) (program enough result) = true ↔
      accepted enough secrets oracle result := by
  rcases result with ⟨key, result⟩
  cases result with
  | none => simp [program, accepted]
  | some output =>
    rcases output with ⟨selections, values, prior⟩
    simp only [program, evalWithAnswerFn_bind, evalWithAnswerFn_fin_mOfFn,
      opening_eval, derivable_eval, evalWithAnswerFn_pure, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    simp only [HashChain.isDerivable_eq_true_iff]
    simp only [accepted, fullScheme, OracleDomains.relabelScheme, OracleDomains.extend,
      FullSourceSimulation.restricted, PatchedWitnessDecoder.base, HashChain.scheme,
      Bool.true_and, decide_eq_true_eq, Set.mem_ofPred_eq]
    tauto

theorem accepted_wins (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (oracle : FullInput bound → Item) (key : ByteChainSecurity.Key) (tree : BaseTree bound) :
    accepted enough secrets oracle (key,
      run (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) oracle key tree Requests.empty) ↔
      wins (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) oracle key tree := by
  have publicKey : (fullScheme bound enough (PatchedWitnessDecoder.base secrets)).pk key = key.2 := rfl
  cases returned : run (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) oracle key tree Requests.empty with
  | none => simp [accepted, wins, returned]
  | some output =>
    rcases output with ⟨selections, values, prior⟩
    simp [accepted, wins, returned, publicKey]

theorem classified_wins (enough : 520 ≤ bound) (secrets : ProbComp (Fin 113 → Item))
    (tables : FullTables bound) (key : ByteChainSecurity.Key) (tree : BaseTree bound) :
    HonestRequestSuffix.classified enough secrets tables key tree Requests.empty (program enough) = true ↔
      wins (fullScheme bound enough (PatchedWitnessDecoder.base secrets)) (liftFull tables) key tree := by
  rw [HonestRequestSuffix.classified, program_eval, accepted_wins]

/-- The useful classified branch is bounded in the original heterogeneous
full-byte game. The proof-service queries carry no adversary budget; the
event explicitly retains final-good after those real classifier reads. -/
theorem reverse_bound (enough : 520 ≤ bound)
    (permutations : ProbComp (Equiv.Perm Generator.KeyMaterial.Cell))
    (publicAdversary : ByteChainSecurity.FullAdversary bound 11) (queries : Nat)
    (bounded : ∀ publicKey, ∀ tree ∈ support (publicAdversary publicKey), tree.Within queries) :
    Pr{let terminal ← $ᵗ (ByteDoubleHash.Input bound → Terminal);
       let roots ← KeySampling.idealSecrets permutations; let family ← Fintype.mPi publicAdversary;
       let result ← RawTableReduction.independent (by omega : 32 ≤ bound)
         (OracleScript.compile terminal (HonestRequestSuffix.program enough terminal roots family Requests.empty (program enough)))}[
      result.1.1 = true ∧ result.2.failed = false] ≤ ByteChainSecurity.securityBound queries := by
  have compared := HonestRequestSuffix.full_randomized_reverse enough (KeySampling.idealSecrets permutations)
    publicAdversary Requests.empty (program enough) (fun _ value => value = true)
  simp only [classified_wins] at compared
  exact compared.trans (ByteChainSecurity.full_advantage_le bound enough ChainAdapter.allowed permutations
    (fun _ => true) (by decide : 0 < 11) publicAdversary queries bounded)

end PQSBImprove.Security.BaseClassifier

/- Unconditional terminal-collision accounting in the actual alpha/RIPEMD
generated-pool experiment. Every generated root is a distinct 60-byte input.
The two independent output tables retain their separate widths. Later private
computation may depend on the full setup; no successful-setup conditioning is
introduced and no random-oracle claim about concrete hashes is made. -/
import PQSBImprove.Security.GeneratedSourceExecution
import PQSBImprove.Security.GeneratedChain

namespace PQSBImprove.Security.GeneratedSetupCharge
open OracleComp OracleSpec TypedHashChain ByteDoubleHash ByteOracleDomains Generator
open Introspection.Malleable Introspection.Malleable.CommitReveal
open scoped ENNReal

variable {bound : Nat}

noncomputable local instance : SampleableType (Outside32 bound → Middle) := instSampleableTypePiFintype
noncomputable local instance : SampleableType (Input bound → Terminal) := instSampleableTypePiFintype

theorem roots_injective (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) :
    Function.Injective (GeneratedPool.root enough cells offsets) := by
  intro left right same
  exact ReferenceKeys.references_bytes_injective cells offsets
    (congrArg (fun input : Outside32 bound => bytes input.val) same)

theorem encoded_injective (enough : 32 ≤ bound) : Function.Injective (encoded enough) := by
  intro left right same
  exact List.ofFn_inj.mp (congrArg bytes same)

theorem pool_at (enough : 520 ≤ bound) (alpha : Outside32 bound → Middle)
    (terminal : Input bound → Terminal) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (index : Fin 113) :
    GeneratedSourceExecution.pool enough alpha terminal cells offsets index =
      terminal (encoded (by omega) (GeneratedPool.tags (by omega) cells offsets alpha index)) := by
  exact GeneratedSourceExecution.terminalBytes_input terminal
    (encoded (by omega) (GeneratedPool.tags (by omega) cells offsets alpha index))

theorem tags_collision (enough : 60 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) :
    Pr{let alpha ← $ᵗ (Outside32 bound → Middle)}[
      ¬ Function.Injective (GeneratedPool.tags enough cells offsets alpha)] ≤
      (Nat.choose 113 2 : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  have estimate := HeterogeneousBounds.table_family_collision (B := Middle)
    (GeneratedPool.root enough cells offsets) (roots_injective enough cells offsets)
  rw [middle_card, Nat.cast_pow, Nat.cast_ofNat] at estimate
  convert estimate using 1
  apply SampleableType.prEvent_uniformSample_inst_irrel

theorem terminal_collision (enough : 520 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (alpha : Outside32 bound → Middle)
    (distinct : Function.Injective (GeneratedPool.tags (by omega) cells offsets alpha)) :
    Pr{let terminal ← $ᵗ (Input bound → Terminal)}[
      ¬ Function.Injective (GeneratedSourceExecution.pool enough alpha terminal cells offsets)] ≤
      (Nat.choose 113 2 : ℝ≥0∞) * (2 ^ 160 : ℝ≥0∞)⁻¹ := by
  have exactPool (terminal : Input bound → Terminal) :
      GeneratedSourceExecution.pool enough alpha terminal cells offsets =
        fun index => terminal (encoded (by omega) (GeneratedPool.tags (by omega) cells offsets alpha index)) :=
    funext (pool_at enough alpha terminal cells offsets)
  simp_rw [exactPool]
  simpa only [terminal_card, Nat.cast_pow, Nat.cast_ofNat] using
    HeterogeneousBounds.table_family_collision (B := Terminal)
      (fun index => encoded (by omega) (GeneratedPool.tags (by omega) cells offsets alpha index))
      ((encoded_injective (by omega)).comp distinct)

/-- Fixed generated secret bytes suffice for the setup bound. The result
does not need independent uniform secret offsets or a guessing assumption. -/
theorem pool_collision (enough : 520 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) :
    Pr{let alpha ← $ᵗ (Outside32 bound → Middle); let terminal ← $ᵗ (Input bound → Terminal)}[
      ¬ Function.Injective (GeneratedSourceExecution.pool enough alpha terminal cells offsets)] ≤
      GeneratedChain.collisionBound := by
  let continuation := fun alpha : Outside32 bound → Middle => do
    let terminal ← $ᵗ (Input bound → Terminal)
    pure (alpha, terminal)
  have bound := prEvent_bind_le_prEvent_add ($ᵗ (Outside32 bound → Middle)) continuation
    (fun alpha => ¬ Function.Injective (GeneratedPool.tags (by omega) cells offsets alpha))
    (fun pair => ¬ Function.Injective (GeneratedSourceExecution.pool enough pair.1 pair.2 cells offsets))
    (ε := (Nat.choose 113 2 : ℝ≥0∞) * (2 ^ 160 : ℝ≥0∞)⁻¹)
    (fun alpha good => by
      simpa only [continuation, prEvent_norm] using terminal_collision enough cells offsets alpha (not_not.mp good))
  simp only [continuation, prEvent_norm] at bound
  exact (bound.trans (add_le_add (tags_collision (by omega) cells offsets) le_rfl)).trans_eq
    (mul_add _ _ _).symm

theorem guard_collision (enough : 520 ≤ bound) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) :
    Pr{let alpha ← $ᵗ (Outside32 bound → Middle); let terminal ← $ᵗ (Input bound → Terminal)}[
      ¬ GuardedSigning.Guard (GeneratedSourceExecution.oracle enough alpha terminal)
        (GeneratedSourceExecution.key enough alpha terminal cells offsets)] ≤
      GeneratedChain.collisionBound := by
  simp_rw [GeneratedSourceExecution.guard_iff]
  exact pool_collision enough cells offsets

abbrev State (bound : Nat) :=
  GuardedSigning.Setup × (Outside32 bound → Middle) × (Input bound → Terminal)

noncomputable def experiment (setups : ProbComp GuardedSigning.Setup) : ProbComp (State bound) := do
  let setup ← setups
  let alpha ← $ᵗ (Outside32 bound → Middle)
  let terminal ← $ᵗ (Input bound → Terminal)
  pure (setup, alpha, terminal)

def Good (enough : 520 ≤ bound) (state : State bound) : Prop :=
  Function.Injective (GeneratedSourceExecution.pool enough state.2.1 state.2.2 state.1.cells state.1.noise)

theorem failure (enough : 520 ≤ bound) (setups : ProbComp GuardedSigning.Setup) :
    Pr{let state ← experiment (bound := bound) setups}[¬ Good enough state] ≤ GeneratedChain.collisionBound := by
  simp only [experiment, prEvent_norm]
  apply prEvent_bind_le
  intro setup _
  simpa only [experiment, Good, prEvent_norm] using pool_collision enough setup.cells setup.noise

/-- Arbitrary later private draws, beta/flat tables, signing and adversarial
continuations do not reweight the failed-setup mass. -/
theorem continuation_failure {Output : Type} (enough : 520 ≤ bound)
    (setups : ProbComp GuardedSigning.Setup) (continuation : State bound → ProbComp Output) :
    Pr{let state ← experiment setups; let _output ← continuation state}[¬ Good enough state] ≤
      GeneratedChain.collisionBound := by
  have erased := prEvent_bind_congr_of_support (experiment (bound := bound) setups)
    (fun state => continuation state >>= fun _ => pure (¬ Good enough state))
    (fun state => pure (¬ Good enough state))
    (fun state _ => prEvent_bind_const (continuation state) (pure (¬ Good enough state)))
  have cleaned : Pr{let state ← experiment setups; let _output ← continuation state}[¬ Good enough state] =
      Pr{let state ← experiment setups}[¬ Good enough state] := by
    simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using erased
  exact cleaned.le.trans (failure enough setups)

theorem continuation_charge {Output : Type} (enough : 520 ≤ bound)
    (setups : ProbComp GuardedSigning.Setup) (continuation : State bound → ProbComp Output)
    (event : State bound → Output → Prop) :
    Pr{let state ← experiment setups; let output ← continuation state}[event state output] ≤
      Pr{let state ← experiment setups; let output ← continuation state}[Good enough state ∧ event state output] +
        GeneratedChain.collisionBound := by
  classical
  let joint := do
    let state ← experiment (bound := bound) setups
    let output ← continuation state
    pure (state, output)
  have split := prEvent_le_prEvent_add_prEvent_of_imp joint
    (p := fun pair => event pair.1 pair.2)
    (q := fun pair => Good enough pair.1 ∧ event pair.1 pair.2)
    (r := fun pair => ¬ Good enough pair.1)
    (fun pair accepted safe => ⟨not_not.mp safe, accepted⟩)
  simp only [joint, prEvent_norm] at split
  exact split.trans (add_le_add le_rfl (continuation_failure enough setups continuation))

end PQSBImprove.Security.GeneratedSetupCharge

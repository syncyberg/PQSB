/- Literal source-search simulation for all four fixed 113-commitment levels.
The admitted source assignment family is proved nonempty. The payload space
allows arbitrary tag choices and actual values, including forged payloads
outside the honest search image. The public simulator uses only its legal
component replies, with no hidden scalar-vector access.

The source search remains guarded against malformed, inconsistent or colliding
setups. This theorem proves Simulatable, not ForgerBound or complete raw-byte
protocol unforgeability. The puzzle checker is an explicit parameter; its
connection to all accepted raw ECV traces is a separate obligation. -/
import PQSBImprove.Security.GuardedSigning
import PQSBImprove.Security.GeneralPayload
import PQSBImprove.Generator.SigningInhabited

namespace PQSBImprove.Security.SourceSimulation
open OracleComp OracleSpec Introspection.Script TypedHashChain Generator
open ConstructionRequests SigningWordFibers
open scoped ENNReal

abbrev Level := Fin 4

def lengths (level : Level) : Fin 8 → Nat := Segwit.gateLimit (55 + level.val)

theorem lengths_valid (level : Level) (index : Fin 8) : 30 ≤ lengths level index := by
  unfold lengths Segwit.gateLimit
  split <;> omega

theorem lengths_bounded (level : Level) (index : Fin 8) : lengths level index ≤ 59 := by
  unfold lengths Segwit.gateLimit
  split <;> omega

noncomputable def construction (secrets : ProbComp (Fin 113 → Item)) (level : Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool) :=
  GeneralPayload.construction
    (GuardedSigning.construction secrets (lengths level)
      (fun publicKey words payload => checker publicKey words (GeneralPayload.embed payload)))
    rfl checker

noncomputable def simulator (level : Level) :=
  GeneralPayload.liftSimulator GeneralPayload.embed
    (GuardedSigning.simulator (lengths level) SigningInhabited.choices_nonempty)

/-- The literal upstream requests and all-event domination fields are
instantiated with no assumed source-support or density premise. -/
theorem simulatable (secrets : ProbComp (Fin 113 → Item)) (level : Level)
    (checker : (Fin 113 → Item) → WordBlock → GeneralPayload.Payload → Bool) :
    (construction secrets level checker).Simulatable (simulator level) SigningSimulation.factor :=
  GeneralPayload.construction_simulatable _ rfl checker _ _
    (GuardedSigning.simulatable secrets (lengths level) _ SigningInhabited.choices_nonempty
      (lengths_valid level) (lengths_bounded level))

/-- Every supported simulator tree makes zero direct base-hash queries.
Its eleven component requests retain the actual signing-oracle responses. -/
theorem simulator_within (level : Level) (publicKey : Fin 113 → Item)
    (tree : SimTree UpstreamInput Item Entry Value 11 (GeneralPayload.Payload × WordBlock))
    (member : tree ∈ support (simulator level publicKey)) : tree.Within 0 :=
  GeneralPayload.liftSimulator_within GeneralPayload.embed _ publicKey 0
    (GuardedSigning.simulator_within (lengths level) SigningInhabited.choices_nonempty publicKey)
    tree member

attribute [local irreducible] SigningWordFibers.wordFilterFactor

set_option maxRecDepth 8192 in
/-- The literal simulation loss uses the proved joint word-fiber bound. -/
theorem factor_lt : SigningSimulation.factor < 1 + 1 / (2 : ℝ≥0∞) ^ 117 := by
  have castBound : (SigningWordFibers.wordFilterFactor : ℝ) <
      ((1 + 1 / (2 : ℚ) ^ 117 : ℚ) : ℝ) := Rat.cast_lt.mpr SigningWordFibers.wordFilterFactor_lt
  have realBound : (SigningWordFibers.wordFilterFactor : ℝ) < 1 + 1 / (2 : ℝ) ^ 117 := by
    simpa only [Rat.cast_add, Rat.cast_one, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using castBound
  have converted := (ENNReal.ofReal_lt_ofReal_iff
    (show (0 : ℝ) < 1 + 1 / (2 : ℝ) ^ 117 by positivity)).mpr realBound
  rw [ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1)
      (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ)^117), ENNReal.ofReal_one,
    ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)^117),
    ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat] at converted
  exact converted

end PQSBImprove.Security.SourceSimulation

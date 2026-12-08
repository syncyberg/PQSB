/- The actual canonical block sampler inherits the raw coordinate-window
bound with the noncanonical table fixed. The source's promoted retained
scan has at most20*T inputs, including the public successful block. The
bound charges actual pre/post calls and a finite window capacity; no
uniform nonce assumption or extra scan-query budget is introduced. -/
import PQSBImprove.Security.CanonicalCoordinateLaw
import PQSBImprove.Security.ReleasedScanInputs

namespace PQSBImprove.Security.SourceCoordinateWindows
open OracleComp OracleSpec Selection Sighash Sighash.CanonicalFields TypedHashChain
open ByteDoubleHash PostRouting CausalByteHistory
open scoped ENNReal

variable {Outer Value : Type}

theorem patched_idempotent (cache : Outer → Option Value) (table : Outer → Value) :
    CoordinateWindowGame.patched cache (CoordinateWindowGame.patched cache table) =
      CoordinateWindowGame.patched cache table := by
  funext query
  cases known : cache query <;> simp only [CoordinateWindowGame.patched, known, Option.getD_none, Option.getD_some]

variable {bound : Nat} {Before After : Type}
    (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes) (fits : blockBound pool first pub ≤ bound)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (alpha : Outside32 bound → Middle) (beta : Middle → Middle)
    (pre : OracleComp (splitSpec bound) Before) (initial : State (Outside32 bound) Middle)
    (scanLabels : Before → List (Outside32 bound ⊕ Middle)) (scanInputs : Before → List Bytes)
    (release : Before → Outside32 bound → Option Middle) (post : Before → OracleComp (splitSpec bound) After)

/-- The full-table event and the fixed-outside canonical-table event are
identical distributions. No adaptive pre-observation is conditioned on. -/
theorem event_law (inputBytes : Outside32 bound ⊕ Middle → Bytes) :
    Pr{let table ← $ᵗ (Outside32 bound → Middle)}[
      CoordinateBackground.Event alpha beta pre initial scanLabels scanInputs release post
        (CanonicalBackground.cache bound pool first pub fits outside) inputBytes table] =
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      CoordinateBackground.Event alpha beta pre initial scanLabels scanInputs release post
        (CanonicalBackground.cache bound pool first pub fits outside) inputBytes
        (PrefixCounting.flat bound pool first pub fits outside answers)] := by
  have law := CanonicalCoordinateLaw.fixed_outside_event bound pool first pub fits outside
    (CoordinateBackground.Event alpha beta pre initial scanLabels scanInputs release post
      (CanonicalBackground.cache bound pool first pub fits outside) inputBytes)
  have pointwise (table : Outside32 bound → Middle) :
      CoordinateBackground.Event alpha beta pre initial scanLabels scanInputs release post
        (CanonicalBackground.cache bound pool first pub fits outside) inputBytes
        (CoordinateWindowGame.patched (CanonicalBackground.cache bound pool first pub fits outside) table) ↔
      CoordinateBackground.Event alpha beta pre initial scanLabels scanInputs release post
        (CanonicalBackground.cache bound pool first pub fits outside) inputBytes table := by
    unfold CoordinateBackground.Event
    rw [patched_idempotent]
  rw [prEvent_congr _ _ _ pointwise] at law
  exact law

theorem probability_bound (inputBytes : Outside32 bound ⊕ Middle → Bytes) (byteBound scanCapacity preQueries postQueries : Nat)
    (lengths : ∀ query, (inputBytes query).length ≤ byteBound)
    (scanBound : ∀ before, FreshCoordinateWindows.capacity (scanInputs before) ≤ scanCapacity)
    (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ before, IsTotalQueryBound (post before) postQueries) :
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      CoordinateBackground.Event alpha beta pre initial scanLabels scanInputs release post
        (CanonicalBackground.cache bound pool first pub fits outside) inputBytes
        (PrefixCounting.flat bound pool first pub fits outside answers)] ≤
      ((preQueries + postQueries : Nat) : ℝ≥0∞) *
        (((scanCapacity + (preQueries + postQueries) * (byteBound + 1 - 32) : Nat) : ℝ≥0∞) / (2 : ℝ≥0∞)^256) := by
  rw [← event_law pool first pub fits outside alpha beta pre initial scanLabels scanInputs release post inputBytes]
  exact CoordinateBackground.probability_bound alpha beta pre initial scanLabels scanInputs release post
    (CanonicalBackground.cache bound pool first pub fits outside) inputBytes byteBound scanCapacity preQueries postQueries
    lengths scanBound preBound postBound

section Source
variable {Nonce : Type} [DecidableEq Nonce]
    (enough : 520 ≤ bound) (contexts : Before → Context) (values : Before → Middle × Middle)
    (nonces : Before → Nonce → SourceByteBounds.Nonce) (attempted : Before → List Nonce) (selected : Before → Option Nonce)

noncomputable def sourceInputs (before : Before) : List Bytes :=
  ReleasedScanInputs.inputs enough pool first pub fits alpha outside (contexts before) (values before)
    (nonces before) (selected before) (attempted before)

/-- The finite source prefix length appears only in the proved window
capacity. The same original pre/post query limits remain unchanged. -/
theorem source_bound (attemptLimit preQueries postQueries : Nat)
    (attemptBound : ∀ before, (attempted before).length ≤ attemptLimit)
    (preBound : IsTotalQueryBound pre preQueries)
    (postBound : ∀ before, IsTotalQueryBound (post before) postQueries) :
    Pr{let answers ← $ᵗ (AdaptiveBlocks.Answers Fields)}[
      CoordinateBackground.Event alpha beta pre initial scanLabels
        (sourceInputs pool first pub fits outside alpha enough contexts values nonces attempted selected)
        release post (CanonicalBackground.cache bound pool first pub fits outside) (inputBytes (by omega : 32 ≤ bound))
        (PrefixCounting.flat bound pool first pub fits outside answers)] ≤
      ((preQueries + postQueries : Nat) : ℝ≥0∞) *
        ((((20 * attemptLimit + (preQueries + postQueries)) * (bound + 1 - 32) : Nat) : ℝ≥0∞) / (2 : ℝ≥0∞)^256) := by
  have capacity (before : Before) : FreshCoordinateWindows.capacity
      (sourceInputs pool first pub fits outside alpha enough contexts values nonces attempted selected before) ≤
        (20 * attemptLimit) * (bound + 1 - 32) :=
    (ReleasedScanInputs.capacity enough pool first pub fits alpha outside (contexts before) (values before)
      (nonces before) (selected before) (attempted before)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 (attemptBound before)))
  simpa only [Nat.add_mul] using probability_bound pool first pub fits outside alpha beta pre initial scanLabels
    (sourceInputs pool first pub fits outside alpha enough contexts values nonces attempted selected) release post
    (inputBytes (by omega : 32 ≤ bound)) bound ((20 * attemptLimit) * (bound + 1 - 32)) preQueries postQueries
    (ReleasedScanInputs.inputBytes_length (by omega)) capacity preBound postBound

end Source
end PQSBImprove.Security.SourceCoordinateWindows

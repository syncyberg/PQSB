/- The retained scan's input windows are determined by alpha, the fixed
outside table, preread result and released position. Neither rejected words
nor the successful word values occur in these input labels. The successful
attempt retains all20 physical inputs; rejected attempts retain11. -/
import PQSBImprove.Security.ReleasedScanAnnotations
import PQSBImprove.Security.FreshCoordinateWindows

namespace PQSBImprove.Security.ReleasedScanInputs
open OracleComp OracleSpec Selection Sighash Sighash.CanonicalFields TypedHashChain
open ByteDoubleHash CausalErasure CausalByteHistory SourceComponentLocality

variable {bound : Nat} {Nonce : Type} [DecidableEq Nonce]

theorem inputBytes_length (enough : 32 ≤ bound) (query : Outside32 bound ⊕ Middle) :
    (inputBytes enough query).length ≤ bound := bytes_bound _

variable (enough : 520 ≤ bound) (pool : Bytecode.CommitmentPool) (first : Nat) (pub : Bytes)
    (fits : blockBound pool first pub ≤ bound) (alpha : Outside32 bound → Middle)
    (outside : CanonicalBlocks.Other bound pool first pub fits → Curve.DigestSampling.Word)
    (context : Context) (values : Middle × Middle) (nonces : Nonce → SourceByteBounds.Nonce)
    (released : Option Nonce)

noncomputable def candidate (index : Nonce) : List (Outside32 bound ⊕ Middle) :=
  if released = some index then SourceScanOrder.candidateLabels enough pool first pub fits alpha outside context values (nonces index)
  else MinimalScan.candidate enough pool first pub fits alpha outside context values (nonces index)

noncomputable def labels (attempted : List Nonce) : List (Outside32 bound ⊕ Middle) :=
  attempted.flatMap (candidate enough pool first pub fits alpha outside context values nonces released)

noncomputable def inputs (attempted : List Nonce) : List Bytes :=
  (labels enough pool first pub fits alpha outside context values nonces released attempted).map (inputBytes (by omega))

theorem candidate_labels (index : Nonce) (hidden : Fin 9 → Middle) :
    (kept (ReleasedScanAnnotations.reveal released index (MinimalScanAnnotations.candidate enough pool first pub fits
      alpha outside context values (nonces index) hidden))).map Sigma.fst =
      candidate enough pool first pub fits alpha outside context values nonces released index := by
  rw [ReleasedScanAnnotations.reveal_kept]
  unfold candidate
  split
  · exact MinimalScanAnnotations.candidate_labels enough pool first pub fits alpha outside context values (nonces index) hidden
  · rw [MinimalScanAnnotations.candidate_kept, MinimalScanReceipts.candidate_labels]

theorem kept_labels (attempted : List Nonce) (hidden : Nonce → Fin 9 → Middle) :
    (kept (attempted.flatMap (fun index => ReleasedScanAnnotations.reveal released index
      (MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces index) (hidden index))))).map Sigma.fst =
      labels enough pool first pub fits alpha outside context values nonces released attempted := by
  rw [MinimalScanAnnotations.kept_flatMap, List.map_flatMap]
  exact List.flatMap_congr (fun index _ => candidate_labels enough pool first pub fits alpha outside context values nonces released index (hidden index))

/-- These are precisely the windows in the retained chronological scan,
not arbitrary windows selected using any rejected response. -/
theorem kept_inputs (attempted : List Nonce) (hidden : Nonce → Fin 9 → Middle) :
    (kept (attempted.flatMap (fun index => ReleasedScanAnnotations.reveal released index
      (MinimalScanAnnotations.candidate enough pool first pub fits alpha outside context values (nonces index) (hidden index))))).map
        (fun entry => inputBytes (by omega : 32 ≤ bound) entry.1) =
      inputs enough pool first pub fits alpha outside context values nonces released attempted := by
  unfold inputs
  rw [← kept_labels enough pool first pub fits alpha outside context values nonces released attempted hidden, List.map_map]
  rfl

theorem candidate_length (index : Nonce) :
    (candidate enough pool first pub fits alpha outside context values nonces released index).length ≤ 20 := by
  unfold candidate
  split
  · rw [SourceScanOrder.candidateLabels_length]
  · rw [MinimalScan.candidate_length]; omega

theorem labels_length (attempted : List Nonce) :
    (labels enough pool first pub fits alpha outside context values nonces released attempted).length ≤ 20 * attempted.length := by
  induction attempted with
  | nil => simp only [labels, List.flatMap_nil, List.length_nil, Nat.mul_zero, le_refl]
  | cons index rest ih =>
    simp only [labels, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have head := candidate_length enough pool first pub fits alpha outside context values nonces released index
    omega

theorem capacity (attempted : List Nonce) :
    FreshCoordinateWindows.capacity (inputs enough pool first pub fits alpha outside context values nonces released attempted) ≤
      (20 * attempted.length) * (bound + 1 - 32) := by
  have bounded : ∀ bytes ∈ inputs enough pool first pub fits alpha outside context values nonces released attempted,
      bytes.length ≤ bound := by
    intro bytes member
    obtain ⟨query, _, rfl⟩ := List.mem_map.mp member
    exact inputBytes_length _ query
  refine (FreshCoordinateWindows.capacity_le _ bound bounded).trans ?_
  rw [inputs, List.length_map]
  exact Nat.mul_le_mul_right _ (labels_length enough pool first pub fits alpha outside context values nonces released attempted)

end PQSBImprove.Security.ReleasedScanInputs

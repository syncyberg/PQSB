/- Construct the actual fixed-r SIGHASH_ALL reference openings from the
partitioned scalar formula. This connects numeric key material to canonical
DER bytes; Python execution, RNG behavior, and conditioning on a rejected
commitment collision remain separate implementation/distribution obligations. -/
module
public import PQSBImprove.Generator.KeyMaterial
public import PQSBImprove.Segwit.Knowledge

@[expose] public section
namespace PQSBImprove.Generator.ReferenceKeys
open Selection Encoding Segwit

/-- Fixed-width unsigned big-endian bytes. The generated scalar range makes
32 bytes exactly the canonical positive DER payload, including its sign byte. -/
def bigEndian : Nat → Nat → Bytes
  | 0, _ => []
  | width + 1, value =>
      UInt8.ofNat (value / 256 ^ width) :: bigEndian width (value % 256 ^ width)

@[simp] theorem bigEndian_length (width value : Nat) : (bigEndian width value).length = width := by
  induction width generalizing value with
  | zero => rfl
  | succ width ih => simp only [bigEndian, List.length_cons, ih]

theorem bigEndian_value (width value : Nat) (fits : value < 256 ^ width) :
    unsigned (bigEndian width value) = value := by
  induction width generalizing value with
  | zero =>
    simp only [pow_zero] at fits
    have zero : value = 0 := by omega
    subst value
    rfl
  | succ width ih =>
    have positive : 0 < 256 ^ width := by positivity
    have headBound : value / 256 ^ width < 256 := by
      apply (Nat.div_lt_iff_lt_mul positive).mpr
      simpa only [pow_succ, Nat.mul_comm] using fits
    simp only [bigEndian, unsigned, bigEndian_length, UInt8.toNat_ofNat',
      Nat.mod_eq_of_lt headBound, ih _ (Nat.mod_lt _ positive)]
    simpa only [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div value (256 ^ width)

theorem scalar_payload_canonical (value : Nat) (minimum : 2 ^ 247 ≤ value)
    (maximum : value < 2 ^ 255) : canonical (bigEndian 32 value) = true := by
  have headBound : value / 256 ^ 31 < 128 := by norm_num at minimum maximum ⊢; omega
  have headByteBound : value / 256 ^ 31 < 2 ^ 8 := headBound.trans (by decide)
  have nextBound : (value % 256 ^ 31) / 256 ^ 30 < 256 := by
    have modulus := Nat.mod_lt value (show 0 < 256 ^ 31 by positivity)
    norm_num at modulus ⊢
    omega
  change decide ((UInt8.ofNat (value / 256 ^ 31)).toNat < 128) &&
    decide (UInt8.ofNat (value / 256 ^ 31) ≠ 0 ∨
      128 ≤ (UInt8.ofNat ((value % 256 ^ 31) / 256 ^ 30)).toNat) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.toNat_ofNat',
    Nat.mod_eq_of_lt headByteBound, Nat.mod_eq_of_lt nextBound]
  refine ⟨headBound, ?_⟩
  by_cases zero : value / 256 ^ 31 = 0
  · right
    norm_num at minimum maximum zero ⊢
    omega
  · left
    intro equality
    have same := congrArg UInt8.toNat equality
    simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt headByteBound, UInt8.toNat_zero] at same
    exact zero same

theorem parseInteger_append (payload rest : Bytes) (valid : canonical payload = true)
    (bounded : payload.length < 256) :
    parseInteger (integerBytes payload ++ rest) = some (payload, rest) := by
  simp only [integerBytes, List.cons_append, List.nil_append, parseInteger,
    UInt8.toNat_ofNat', Nat.mod_eq_of_lt bounded, List.length_append,
    Nat.le_add_right, List.take_left, List.drop_left, valid, and_self, ↓reduceIte]

theorem signature_length (signature : Signature) :
    signature.bytes.length = signature.rBytes.length + signature.sBytes.length + 7 := by
  simp only [Signature.bytes, List.length_append, List.length_cons, List.length_nil, integerBytes_length]
  omega

theorem parseSignature_bytes (signature : Signature)
    (rValid : canonical signature.rBytes = true) (sValid : canonical signature.sBytes = true)
    (minimum : 9 ≤ signature.rBytes.length + signature.sBytes.length + 7)
    (maximum : signature.rBytes.length + signature.sBytes.length + 7 ≤ 73) :
    parseSignature signature.bytes = some signature := by
  have rBound : signature.rBytes.length < 256 := by omega
  have sBound : signature.sBytes.length < 256 := by omega
  have totalBound : signature.rBytes.length + signature.sBytes.length + 4 < 256 := by omega
  have length := signature_length signature
  have header : (UInt8.ofNat (signature.rBytes.length + signature.sBytes.length + 4)).toNat + 3 =
      signature.bytes.length := by
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt totalBound, length]
  unfold parseSignature
  simp only [Signature.bytes, List.cons_append, List.nil_append, List.append_assoc] at *
  simp only [length, minimum, maximum, header, and_self, ↓reduceIte]
  rw [parseInteger_append _ _ rValid rBound]
  simp only [bind, Option.bind]
  rw [parseInteger_append _ _ sValid sBound]

/-- The pinned half-generator x coordinate has a 21-byte positive DER payload. -/
def rPayload : Bytes := bigEndian 21 PQSB.secpR

theorem rPayload_length : rPayload.length = 21 := bigEndian_length _ _
theorem rPayload_value : unsigned rPayload = PQSB.secpR :=
  bigEndian_value _ _ (by decide +kernel)
theorem rPayload_canonical : canonical rPayload = true := by decide +kernel

def signature (cell : KeyMaterial.Cell) (offset : KeyMaterial.Offset) : Signature :=
  ⟨rPayload, bigEndian 32 (KeyMaterial.scalar cell offset), 1⟩

theorem signature_r (cell : KeyMaterial.Cell) (offset : KeyMaterial.Offset) :
    (signature cell offset).r = PQSB.secpR := rPayload_value

theorem signature_s (cell : KeyMaterial.Cell) (offset : KeyMaterial.Offset) :
    (signature cell offset).s = KeyMaterial.scalar cell offset := by
  apply bigEndian_value
  exact (KeyMaterial.scalar_bounds cell offset).2.trans_lt (by decide +kernel)

theorem signature_canonical_s (cell : KeyMaterial.Cell) (offset : KeyMaterial.Offset) :
    canonical (signature cell offset).sBytes = true := by
  apply scalar_payload_canonical
  · simpa only [KeyMaterial.lower_eq] using (KeyMaterial.scalar_bounds cell offset).1
  · exact (KeyMaterial.scalar_bounds cell offset).2.trans_lt (by decide +kernel)

theorem signature_bytes_length (cell : KeyMaterial.Cell) (offset : KeyMaterial.Offset) :
    (signature cell offset).bytes.length = 60 := by
  rw [signature_length]
  simp only [signature, rPayload_length, bigEndian_length]

theorem signature_parsed (cell : KeyMaterial.Cell) (offset : KeyMaterial.Offset) :
    parseSignature (signature cell offset).bytes = some (signature cell offset) := by
  apply parseSignature_bytes _ rPayload_canonical (signature_canonical_s cell offset)
  · simp only [signature, rPayload_length, bigEndian_length]; decide
  · simp only [signature, rPayload_length, bigEndian_length]; decide

theorem signature_inRange (cell : KeyMaterial.Cell) (offset : KeyMaterial.Offset) :
    (signature cell offset).InRange := by
  unfold Signature.InRange
  rw [signature_r, signature_s]
  exact ⟨PQSB.secpR_pos, by decide +kernel, KeyMaterial.scalar_range cell offset⟩

/-- A generated scalar becomes an original committed opening with fixed r,
strict canonical DER, an in-range s scalar, and the SIGHASH_ALL suffix. -/
def opening (cell : KeyMaterial.Cell) (offset : KeyMaterial.Offset) : ReferenceOpening where
  bytes := (signature cell offset).bytes
  signature := signature cell offset
  parsed := signature_parsed cell offset
  inRange := signature_inRange cell offset
  fixedR := signature_r cell offset
  sighashAll := rfl

/-- Preserve the shuffled cell and its index-associated offset, exactly as in
the source's list comprehension. The permutation is not assumed uniform. -/
def references (cells : Equiv.Perm KeyMaterial.Cell) (offsets : KeyMaterial.Cell → KeyMaterial.Offset)
    (index : Fin 113) : ReferenceOpening := opening (cells index) (offsets index)

theorem references_scalar (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (index : Fin 113) :
    (references cells offsets index).signature.s = KeyMaterial.generated cells offsets index :=
  signature_s _ _

theorem references_bytes_length (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (index : Fin 113) :
    (references cells offsets index).bytes.length = 60 := signature_bytes_length _ _

theorem references_tag_length (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (index : Fin 113) :
    (referenceTag (references cells offsets index)).length = 32 := Hash.SHA256.digestBytes_length _

theorem references_commitment_length (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (index : Fin 113) :
    (List.ofFn (referencePool Hash.scriptHash (references cells offsets) index)).length = 20 :=
  List.length_ofFn

attribute [local irreducible] KeyMaterial.scalar

/-- Distinct source cells imply distinct canonical encoded secrets. The proof
uses parser determinism and the proved numeric generator injectivity. -/
theorem references_bytes_injective (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) :
    Function.Injective (fun index => (references cells offsets index).bytes) := by
  intro left right sameBytes
  change (references cells offsets left).bytes = (references cells offsets right).bytes at sameBytes
  have parsed := (references cells offsets left).parsed
  rw [sameBytes, (references cells offsets right).parsed] at parsed
  have sameScalars := congrArg Signature.s (Option.some.inj parsed)
  rw [references_scalar, references_scalar] at sameScalars
  exact KeyMaterial.generated_injective cells offsets sameScalars.symm

/-- Generated reference keys rule out the duplicate-secret exception for every
selection and every prior disclosure set. SHA256 collisions remain explicit. -/
theorem no_selected_duplicate (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (openings tags : Finset (Fin 113))
    (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113) :
    ¬ SelectedDuplicateSecret (references cells offsets) openings tags openingIndices tagIndices := by
  intro duplicate
  obtain ⟨left, right, different, same⟩ := duplicate.exists_distinct
  exact different (references_bytes_injective cells offsets same)

theorem indexed_values_disclosed_or_collision (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (openings tags : Finset (Fin 113))
    (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113)
    (known : IndexedValuesKnown (references cells offsets) openings tags openingIndices tagIndices) :
    DisclosedIndices openings tags openingIndices tagIndices ∨
      SelectedTagSHA256Collision (references cells offsets) openings tags tagIndices := by
  rcases indexed_values_disclosed_or_exception (references cells offsets) openings tags
      openingIndices tagIndices known with disclosed | duplicate | collision
  · exact Or.inl disclosed
  · exact (no_selected_duplicate cells offsets openings tags openingIndices tagIndices duplicate).elim
  · exact Or.inr collision

theorem witness_values_disclosed_or_collision (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (openings tags : Finset (Fin 113))
    {frames : List Frame} {witness : Stack}
    (openingIndices : Fin 8 → Fin 113) (tagIndices : Fin 3 → Fin 113)
    (known : WitnessValuesKnown (references cells offsets) openings tags frames witness)
    (openingOrigins : OpeningReferencesAt (references cells offsets) frames openingIndices)
    (tagOrigins : TagReferencesAt (references cells offsets) witness tagIndices) :
    DisclosedIndices openings tags openingIndices tagIndices ∨
      SelectedTagSHA256Collision (references cells offsets) openings tags tagIndices :=
  indexed_values_disclosed_or_collision cells offsets openings tags openingIndices tagIndices
    (known.indexed openingOrigins tagOrigins)

/-- Instantiate the same-trace prior-disclosure counting predicate with the
actual generated keys. Value knowledge either reaches that predicate or gives
an explicit SHA256 collision; duplicate scalar/encoding events are impossible. -/
theorem known_prior_digest_or_collision
    (hash : Bool → Bytes → Fin 20 → UInt8) (hash256 : Sighash.Hash256)
    (transaction : Sighash.Context) (cells : Equiv.Perm KeyMaterial.Cell)
    (offsets : KeyMaterial.Cell → KeyMaterial.Offset) (openings tags : Finset (Fin 113))
    {tail before : Bytes} {first : Nat} {frames : List Frame} {witness : Stack}
    {openingIndices : Fin 8 → Fin 113} {tagIndices : Fin 3 → Fin 113}
    (accepted : PQSB.TagAccepts 113 openingIndices tagIndices)
    (checks : ECVGates (Curve.environment hash hash256 transaction) tail (limits first) before frames)
    (known : WitnessValuesKnown (references cells offsets) openings tags frames witness)
    (openingOrigins : OpeningReferencesAt (references cells offsets) frames openingIndices)
    (tagOrigins : TagReferencesAt (references cells offsets) witness tagIndices) :
    let environment := Curve.environment hash hash256 transaction
    canonicalGateMessages environment first before tail ∈
      Curve.PriorDigestSet (gateLimit first) (fun index => (KeyMaterial.generated cells offsets index : ZMod scalarOrder))
        (otherGateMessagesAfter environment first before tail)
        (otherGateMessagesBefore environment first before tail) openings tags ∨
      SelectedTagSHA256Collision (references cells offsets) openings tags tagIndices := by
  rcases Segwit.known_prior_digest_or_exception hash hash256 transaction (references cells offsets)
      openings tags accepted checks known openingOrigins tagOrigins with bounded | duplicate | collision
  · left
    simpa only [references_scalar] using bounded
  · exact (no_selected_duplicate cells offsets openings tags openingIndices tagIndices duplicate).elim
  · exact Or.inr collision

end PQSBImprove.Generator.ReferenceKeys

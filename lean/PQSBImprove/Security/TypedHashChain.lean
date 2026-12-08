/- Finite heterogeneous SHA256/RIPEMD160 interfaces and their deterministic
embedding into the pinned upstream HashChain definitions. The two output
widths have separate uniform samplers. The embedded table is not uniform on
the upstream homogeneous table space, so the upstream advantage theorems do
not apply to this embedding without a new heterogeneous security reduction.
Inputs here are bounded witness items (at most 520 bytes); this module makes
no claim about arbitrary-length oracle queries or concrete hash security.
Restricting an adversary's oracle queries to these items is a separate game
restriction: queries outside the domain require an additional reduction. -/
import PQSBImprove.Security.HashChain

namespace PQSBImprove.Security.TypedHashChain
open Selection Segwit Encoding Finset Introspection.Malleable OracleComp
open scoped ENNReal

/-- A finite representation retains the exact length, including empty items. -/
abbrev BoundedBytes (bound : Nat) := Σ length : Fin (bound + 1), List.Vector UInt8 length.val
abbrev Item := BoundedBytes 520
abbrev Middle := Fin 32 → UInt8
abbrev Terminal := Fin 20 → UInt8

def bytes {bound : Nat} (item : BoundedBytes bound) : Bytes := item.2.val

@[simp] theorem bytes_length {bound : Nat} (item : BoundedBytes bound) :
    (bytes item).length = item.1.val := item.2.property

theorem bytes_bound {bound : Nat} (item : BoundedBytes bound) : (bytes item).length ≤ bound := by
  rw [bytes_length]
  exact Nat.le_of_lt_succ item.1.isLt

def ofBytes {bound : Nat} (value : Bytes) (bounded : value.length ≤ bound) : BoundedBytes bound :=
  ⟨⟨value.length, Nat.lt_succ_of_le bounded⟩, ⟨value, rfl⟩⟩

@[simp] theorem bytes_ofBytes {bound : Nat} (value : Bytes) (bounded : value.length ≤ bound) :
    bytes (ofBytes value bounded) = value := rfl

theorem bytes_injective (bound : Nat) : Function.Injective (@bytes bound) := by
  intro left right same
  rcases left with ⟨leftLength, leftValue⟩
  rcases right with ⟨rightLength, rightValue⟩
  have lengthSame : leftLength = rightLength := by
    apply Fin.ext
    simpa only [bytes_length] using congrArg List.length same
  subst rightLength
  congr 1
  exact Subtype.ext same

def embedMiddle (value : Middle) : Item := ofBytes (List.ofFn value) (by simp)
def embedTerminal (value : Terminal) : Item := ofBytes (List.ofFn value) (by simp)

@[simp] theorem bytes_embedMiddle (value : Middle) : bytes (embedMiddle value) = List.ofFn value := rfl
@[simp] theorem bytes_embedTerminal (value : Terminal) : bytes (embedTerminal value) = List.ofFn value := rfl

theorem embedMiddle_injective : Function.Injective embedMiddle := by
  intro left right same
  exact List.ofFn_inj.mp (congrArg bytes same)

theorem embedTerminal_injective : Function.Injective embedTerminal := by
  intro left right same
  exact List.ofFn_inj.mp (congrArg bytes same)

theorem embed_disjoint (middle : Middle) (terminal : Terminal) :
    embedMiddle middle ≠ embedTerminal terminal := by
  intro same
  have length := congrArg (fun item : Item => (bytes item).length) same
  simp only [bytes_embedMiddle, bytes_embedTerminal, List.length_ofFn] at length
  contradiction

def decodeFixed (width : Nat) (value : Bytes) : Option (Fin width → UInt8) :=
  if size : value.length = width then some (fun i => value[i.val]'(by omega)) else none

theorem decodeFixed_none_iff (width : Nat) (value : Bytes) :
    decodeFixed width value = none ↔ value.length ≠ width := by
  simp [decodeFixed]

@[simp] theorem decodeFixed_ofFn {width : Nat} (value : Fin width → UInt8) :
    decodeFixed width (List.ofFn value) = some value := by
  simp [decodeFixed]

theorem decode_sha256 (value : Bytes) :
    decodeFixed 32 (Hash.SHA256.digestBytes value) = some (Hash.sha256 value) := by
  rw [← Hash.sha256_bytes, decodeFixed_ofFn]

theorem decode_ripemd160 (value : Bytes) :
    decodeFixed 20 (Hash.RIPEMD160.digestBytes value) = some (Hash.ripemd160 value) := by
  rw [← Hash.ripemd160_bytes, decodeFixed_ofFn]

theorem middle_card : Fintype.card Middle = 2 ^ 256 := by
  rw [Fintype.card_pi_const, ← FinEnum.card_eq_fintypeCard (α := UInt8), FinEnum.card_UInt8,
    ← pow_mul]

theorem terminal_card : Fintype.card Terminal = 2 ^ 160 := by
  rw [Fintype.card_pi_const, ← FinEnum.card_eq_fintypeCard (α := UInt8), FinEnum.card_UInt8,
    ← pow_mul]

/-- A query identifies its algorithm. RIPEMD160 accepts every bounded item,
including malformed tag lengths; no invalid value is silently discarded. -/
abbrev Input := Item ⊕ Item
def spec : OracleSpec Input
  | .inl _ => Middle
  | .inr _ => Terminal

instance rangeSampleable : ∀ query, SampleableType (spec query)
  | .inl _ => inferInstanceAs (SampleableType Middle)
  | .inr _ => inferInstanceAs (SampleableType Terminal)

/-- Independent complete finite tables retain the usual repeated-query
consistency. This is an ideal experiment, separate from concrete algorithms. -/
abbrev Tables := (Item → Middle) × (Item → Terminal)

@[reducible] noncomputable def tableSampler : SampleableType Tables := SampleableType.ofFintype Tables
noncomputable def idealTables : ProbComp Tables := tableSampler.selectElem

theorem sample_middle_point (value : Middle) :
    Pr{let sampled ← $ᵗ Middle}[sampled = value] = (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  rw [SampleableType.prEvent_uniformSample_eq_singleton, middle_card, Nat.cast_pow, Nat.cast_ofNat]

theorem sample_terminal_point (value : Terminal) :
    Pr{let sampled ← $ᵗ Terminal}[sampled = value] = (2 ^ 160 : ℝ≥0∞)⁻¹ := by
  rw [SampleableType.prEvent_uniformSample_eq_singleton, terminal_card, Nat.cast_pow, Nat.cast_ofNat]

def answer (tables : Tables) : (query : Input) → spec query
  | .inl item => tables.1 item
  | .inr item => tables.2 item

def concrete : Tables :=
  (fun item => Hash.sha256 (bytes item), fun item => Hash.ripemd160 (bytes item))

abbrev UpstreamInput := HashChain.In Item Item 1
abbrev UpstreamTable := UpstreamInput → Item

def liftTable (tables : Tables) : UpstreamTable
  | .inl item => embedMiddle (tables.1 item)
  | .inr (_, item) => embedTerminal (tables.2 item)

theorem commit_eq (tables : Tables) (secrets : Fin 113 → Item) (index : Fin 113) :
    HashChain.commit (liftTable tables) secrets index =
      embedTerminal (tables.2 (embedMiddle (tables.1 (secrets index)))) := rfl

theorem honestVal_zero (tables : Tables) (secrets : Fin 113 → Item) (index : Fin 113) :
    HashChain.honestVal (liftTable tables) secrets index 0 = .inl (secrets index) := rfl

theorem honestVal_one (tables : Tables) (secrets : Fin 113 → Item) (index : Fin 113) :
    HashChain.honestVal (liftTable tables) secrets index 1 =
      .inr (embedMiddle (tables.1 (secrets index))) := rfl

theorem checkOpening_root (tables : Tables) (pool : Fin 113 → Terminal)
    (index : Fin 113) (item : Item) :
    HashChain.checkOpening (liftTable tables) (fun i => embedTerminal (pool i))
      (index, 0) (.inl item) =
      decide (tables.2 (embedMiddle (tables.1 item)) = pool index) := by
  simp only [HashChain.checkOpening, HashChain.Val.toIn, HashChain.evalIn, HashChain.hashTo,
    HashChain.In.level, liftTable, Nat.lt_irrefl, ite_false, embedTerminal_injective.eq_iff]

theorem checkOpening_tag (tables : Tables) (pool : Fin 113 → Terminal)
    (index : Fin 113) (item : Item) :
    HashChain.checkOpening (liftTable tables) (fun i => embedTerminal (pool i))
      (index, 1) (.inr item) = decide (tables.2 item = pool index) := by
  simp [HashChain.checkOpening, HashChain.Val.toIn, HashChain.evalIn, HashChain.hashTo,
    HashChain.In.level, liftTable, embedTerminal_injective.eq_iff]

def referenceItem (reference : ReferenceOpening) : Item :=
  ofBytes reference.bytes (by have bound := (parseSignature_sound reference.parsed).2.2.2.2.2; omega)

@[simp] theorem bytes_referenceItem (reference : ReferenceOpening) :
    bytes (referenceItem reference) = reference.bytes := rfl

theorem concrete_commit_bytes (references : Fin 113 → ReferenceOpening) (index : Fin 113) :
    bytes (HashChain.commit (liftTable concrete) (fun i => referenceItem (references i)) index) =
      List.ofFn (referencePool Hash.scriptHash references index) := by
  rw [commit_eq]
  simp only [concrete, bytes_embedTerminal, bytes_embedMiddle, bytes_referenceItem,
    referencePool, Hash.scriptHash_true, Hash.hash160, Hash.sha256_bytes]

theorem concrete_root_check (pool : Fin 113 → Terminal) (index : Fin 113) (item : Item) :
    HashChain.checkOpening (liftTable concrete) (fun i => embedTerminal (pool i))
      (index, 0) (.inl item) = decide (Hash.hash160 (bytes item) = pool index) := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkOpening_root, decide_eq_true_eq, concrete, bytes_embedMiddle,
    Hash.sha256_bytes, Hash.hash160]
  exact decide_eq_true_iff.symm

theorem concrete_tag_check (pool : Fin 113 → Terminal) (index : Fin 113) (item : Item) :
    HashChain.checkOpening (liftTable concrete) (fun i => embedTerminal (pool i))
      (index, 1) (.inr item) = decide (Hash.ripemd160 (bytes item) = pool index) := by
  rw [checkOpening_tag]
  rfl

/-- A non-32-byte tag that authenticates to an honest commitment is an explicit
RIPEMD160 collision; the typed intermediate interface does not assume it away. -/
theorem malformed_tag_collision (reference : ReferenceOpening) (tag : Item)
    (malformed : decodeFixed 32 (bytes tag) = none)
    (accepted : Hash.ripemd160 (bytes tag) = Hash.hash160 reference.bytes) :
    bytes tag ≠ referenceTag reference ∧
      Hash.ripemd160 (bytes tag) = Hash.ripemd160 (referenceTag reference) := by
  constructor
  · intro same
    have wrongLength := (decodeFixed_none_iff 32 (bytes tag)).mp malformed
    rw [same, referenceTag, Hash.SHA256.digestBytes_length] at wrongLength
    contradiction
  · exact accepted

def emptyItem : Item := ofBytes [] (by simp)
def emptyTable : UpstreamTable := fun _ => emptyItem

/-- A concrete missing homogeneous-table outcome witnesses the support gap.
In particular, finiteness of the codomain does not make the lifted table uniform. -/
theorem liftTable_ne_empty (tables : Tables) : liftTable tables ≠ emptyTable := by
  intro same
  have atRoot := congrArg (fun table : UpstreamTable =>
    (bytes (table (.inl emptyItem))).length) same
  simp only [liftTable, bytes_embedMiddle, List.length_ofFn, emptyTable,
    emptyItem, bytes_ofBytes, List.length_nil] at atRoot
  contradiction

/-- No distribution on faithful heterogeneous tables becomes the upstream
uniform homogeneous table after this embedding. The proof uses support, so it
also excludes a mere distributional identification of the two experiments. -/
theorem lifted_not_uniform (sampler : ProbComp Tables) (uniform : SampleableType UpstreamTable) :
    ¬ (liftTable <$> sampler) =ᵈ uniform.selectElem := by
  let := uniform
  change ¬ (liftTable <$> sampler) =ᵈ ($ᵗ UpstreamTable)
  intro same
  have supportSame := support_eq_of_evalDistEq same
  have present : emptyTable ∈ support (liftTable <$> sampler) := by
    rw [supportSame]
    exact mem_support_uniformSample UpstreamTable
  obtain ⟨tables, _, equal⟩ := mem_support_map_peel liftTable sampler present
  exact liftTable_ne_empty tables equal.symm

end PQSBImprove.Security.TypedHashChain

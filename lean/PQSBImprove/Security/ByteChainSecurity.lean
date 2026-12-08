/- Generated-reference hash-chain security for arbitrary finite byte domains.
The larger domain is reduced exactly to the proved heterogeneous scheme game;
no assumed security inequality remains in this specialization. The experiment
uses independent ideal SHA256/RIPEMD160 tables and ideal separated-cell offsets.
It neither asserts a uniform infinite table nor identifies concrete hashes,
Python randomness, or setup-conditioned sampling with those ideal experiments. -/
import PQSBImprove.Security.ByteOracleDomains
import PQSBImprove.Security.HeterogeneousSecurity

namespace PQSBImprove.Security.ByteChainSecurity
open OracleComp OracleSpec TypedHashChain Introspection.Malleable
open HeterogeneousForgery
open scoped ENNReal

abbrev Key := (Fin 113 → Item) × (Fin 113 → Item)
abbrev FullAdversary (bound t : Nat) :=
  Adversary (ByteOracleDomains.FullInput bound) Item (Fin 113 → Item)
    (HashChain.Sel 113 1) (HashChain.Val Item Item) t

/-- The literal pinned hash-chain scheme, instantiated with the exact ideal
separated-cell reference-opening sampler. -/
noncomputable def honestScheme {t : Nat}
    (allowed : (Fin t → Option (HashChain.Sel 113 1)) → Fin t → HashChain.Sel 113 1 → Bool)
    (permutations : ProbComp (Equiv.Perm Generator.KeyMaterial.Cell))
    (admissible : (Fin t → HashChain.Sel 113 1) → Bool) (positive : 0 < t) :
    Scheme UpstreamInput Item Key (Fin 113 → Item)
      (HashChain.Sel 113 1) (HashChain.Val Item Item) t :=
  HashChain.scheme (KeySampling.idealSecrets permutations) allowed admissible positive

noncomputable def securityBound (queries : Nat) : ℝ≥0∞ :=
  HeterogeneousSecurity.attackBound 113 queries (Generator.KeyMaterial.spread : ℝ≥0∞)⁻¹ +
    GeneratedChain.collisionBound

/-- The two birthday terms concern honest-chain collisions, not duplicate
generated secrets: those secrets are injective for every supported sample. -/
theorem securityBound_eq (queries : Nat) :
    securityBound queries =
      ((queries + 1 : Nat) : ℝ≥0∞) * 113 *
        ((Generator.KeyMaterial.spread : ℝ≥0∞)⁻¹ +
          2 * (2 ^ 256 : ℝ≥0∞)⁻¹ + (2 ^ 160 : ℝ≥0∞)⁻¹) +
        6328 * ((2 ^ 256 : ℝ≥0∞)⁻¹ + (2 ^ 160 : ℝ≥0∞)⁻¹) := by
  simp only [securityBound, HeterogeneousSecurity.attackBound, GeneratedChain.collisionBound,
    show Nat.choose 113 2 = 6328 from by decide, Nat.cast_ofNat]

/-- Sampler transport uses the proved distribution law, avoiding reduction
of the finite table implementation while aligning exact game presentations. -/
private theorem uniform_ideal_bind (continuation : Tables → ProbComp Prop) :
    prEvent (@uniformSample Tables tableSampler >>= continuation) =
      prEvent (idealTables >>= continuation) := by
  simpa only [id_map] using
    ((HeterogeneousForgery.idealTables_law tableSampler).bind_left continuation).prEvent_eq id |>.symm

/-- This is the proved literal scheme bound, expressed in keygen/public-key
game form required by the exact outside-domain simulation. -/
theorem honest_advantage_le {t : Nat}
    (allowed : (Fin t → Option (HashChain.Sel 113 1)) → Fin t → HashChain.Sel 113 1 → Bool)
    (permutations : ProbComp (Equiv.Perm Generator.KeyMaterial.Cell))
    (admissible : (Fin t → HashChain.Sel 113 1) → Bool) (positive : 0 < t)
    (adversary : ChainAdversary 113 t) (queries : Nat)
    (bounded : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within queries) :
    Pr{let inside ← @uniformSample Tables tableSampler;
       let key ← (honestScheme allowed permutations admissible positive).keygen (liftTable inside);
       let tree ← adversary ((honestScheme allowed permutations admissible positive).pk key)}[
      wins (honestScheme allowed permutations admissible positive) (liftTable inside) key tree] ≤
      securityBound queries := by
  have proved := HeterogeneousSecurity.generated_advantage_le allowed permutations admissible
    positive adversary queries bounded
  simp only [HeterogeneousSecurity.game, prEvent_norm] at proved
  rw [uniform_ideal_bind]
  simpa only [honestScheme, HashChain.keygen_eq, HashChain.pk_eq, prEvent_norm,
    securityBound] using proved

/-- Every full finite byte-query adversary is covered by the proved bound.
The reduction preserves its public key, signing requests and final winning
predicate, while its simulated honest-domain tree has at most the original
number of queries. The bound is independent of the maximum input length. -/
theorem full_advantage_le {t : Nat} (bound : Nat) (enough : 520 ≤ bound)
    (allowed : (Fin t → Option (HashChain.Sel 113 1)) → Fin t → HashChain.Sel 113 1 → Bool)
    (permutations : ProbComp (Equiv.Perm Generator.KeyMaterial.Cell))
    (admissible : (Fin t → HashChain.Sel 113 1) → Bool) (positive : 0 < t)
    (adversary : FullAdversary bound t) (queries : Nat)
    (bounded : ∀ publicKey, ∀ tree ∈ support (adversary publicKey), tree.Within queries) :
    Pr{let full ← @uniformSample (ByteOracleDomains.FullTables bound) (ByteOracleDomains.fullSampler bound);
       let key ← (ByteOracleDomains.fullScheme bound enough
         (honestScheme allowed permutations admissible positive)).keygen (ByteOracleDomains.liftFull full);
       let tree ← adversary ((honestScheme allowed permutations admissible positive).pk key)}[
      wins (ByteOracleDomains.fullScheme bound enough (honestScheme allowed permutations admissible positive))
        (ByteOracleDomains.liftFull full) key tree] ≤ securityBound queries :=
  ByteOracleDomains.full_advantage_le bound enough (honestScheme allowed permutations admissible positive)
    queries (securityBound queries)
    (fun honest boundedHonest => honest_advantage_le allowed permutations admissible positive
      honest queries boundedHonest) adversary bounded

end PQSBImprove.Security.ByteChainSecurity

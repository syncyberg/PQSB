/- The original deterministic public pre/post client is an actual public
descriptor, parameterized only by its public commitment pool. A family of
these descriptors and offers can be sampled before the private background;
the exact marginal law retains the same state-dependent public key and
arbitrary later computation. -/
import PQSBImprove.Security.GeneratedBaseBounds

noncomputable section
namespace PQSBImprove.Security.GeneratedClientFamilies
open OracleComp OracleSpec Selection Segwit Transaction Sighash CanonicalFields
open TypedHashChain ByteDoubleHash Generator
open scoped ENNReal

/-- The continuation may itself sample tables or execute an adaptive client.
Selecting one coordinate of the independent family changes no joint law. -/
theorem family_bind {Index Draw State Result : Type} [Fintype Index]
    (draw : Index → ProbComp Draw) (states : ProbComp State) (index : State → Index)
    (next : State → Draw → ProbComp Result) :
    (do let family ← Fintype.mPi draw
        let state ← states
        next state (family (index state))) =ᵈ
    (do let state ← states
        let value ← draw (index state)
        next state value) := by
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  apply EvalDistEq.bind_right
  intro state
  simpa only [bind_map_left, Function.eval] using
    (HonestRequestGame.family_read draw (index state)).bind_left (next state)

variable {bound count : Nat} {Before After : Type}
    (large : 4000000 ≤ bound)
    (contexts : Before → Context) (builders : ∀ before, GeneratedSourceExecution.Builder (contexts before))
    (publicPre : Bytecode.CommitmentPool → OracleComp (SharedBaseQueries.RawSpec bound) Before)
    (publicPost : Bytecode.CommitmentPool → SourceExecution.Prior bound Before →
      SourceExecution.Release count GeneralPayload.Payload → OracleComp (SharedBaseQueries.RawSpec bound) After)

def client (publicKey : HonestRequestGame.PublicKey) : CheckedOfferedTrees.Client bound count Before After where
  contexts := contexts
  components := GeneratedSourceExecution.components (Nat.le_trans (by decide : 520 ≤ 4000000) large) contexts builders
  pre := publicPre (FullChallengeProgram.publicPool publicKey)
  post := publicPost (FullChallengeProgram.publicPool publicKey)

def clients (publicKey : HonestRequestGame.PublicKey) : ProbComp (CheckedOfferedTrees.Client bound count Before After) :=
  pure (client large contexts builders publicPre publicPost publicKey)

theorem supported (publicKey : HonestRequestGame.PublicKey)
    (description : CheckedOfferedTrees.Client bound count Before After)
    (present : description ∈ support (clients large contexts builders publicPre publicPost publicKey)) :
    description = client large contexts builders publicPre publicPost publicKey := by
  simpa only [clients, support_pure, Set.mem_singleton_iff] using present

theorem pre_bound (preQueries : Nat)
    (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (publicKey : HonestRequestGame.PublicKey) (description : CheckedOfferedTrees.Client bound count Before After)
    (present : description ∈ support (clients large contexts builders publicPre publicPost publicKey)) :
    IsTotalQueryBound description.pre preQueries := by
  rw [supported large contexts builders publicPre publicPost publicKey description present]
  exact preBound _

theorem post_bound (postQueries : Nat)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries)
    (publicKey : HonestRequestGame.PublicKey) (description : CheckedOfferedTrees.Client bound count Before After)
    (present : description ∈ support (clients large contexts builders publicPre publicPost publicKey))
    (prior : SourceExecution.Prior bound Before) (released : SourceExecution.Release count GeneralPayload.Payload) :
    IsTotalQueryBound (description.post prior released) postQueries := by
  rw [supported large contexts builders publicPre publicPost publicKey description present]
  exact postBound _ _ _

/-- The no-release family has the exact original client at the actual
public key, including an arbitrary subsequent stateful experiment. -/
theorem idle_marginal {State Result : Type} (states : ProbComp State)
    (publicKey : State → HonestRequestGame.PublicKey)
    (next : State → CheckedOfferedTrees.Client bound count Before After → ProbComp Result) :
    (do let family ← Fintype.mPi (clients large contexts builders publicPre publicPost)
        let state ← states
        next state (family (publicKey state))) =ᵈ
    (do let state ← states
        next state (client large contexts builders publicPre publicPost (publicKey state))) := by
  simpa only [clients, pure_bind] using
    family_bind (clients large contexts builders publicPre publicPost) states publicKey next

/-- The original source request-tree choice is retained literally. Lifting
its oracle labels does not resample the offer or its schedule position. -/
theorem offered_marginal {State Result : Type} (level : SourceSimulation.Level)
    (states : ProbComp State) (publicKey : State → HonestRequestGame.PublicKey)
    (next : State → CheckedOfferedTrees.Descriptor bound count Before After → ProbComp Result) :
    (do let family ← Fintype.mPi (CheckedOfferedTrees.descriptions large level
          (clients large contexts builders publicPre publicPost))
        let state ← states
        next state (family (publicKey state))) =ᵈ
    (do let state ← states
        let choice ← FixedScheduleSimulation.simulator level (List.ofFn (id : Fin count → Fin count)) (publicKey state)
        next state (client large contexts builders publicPre publicPost (publicKey state),
          choice.map (fun (pair : Fin count × FixedScheduleSimulation.RequestTree) => (pair.1,
            FullSourceSimulation.liftTree (Nat.le_trans (by decide : 520 ≤ 4000000) large) pair.2)))) := by
  have law := family_bind (CheckedOfferedTrees.descriptions large level
    (clients large contexts builders publicPre publicPost)) states publicKey next
  simpa only [CheckedOfferedTrees.descriptions, clients, pure_bind, bind_assoc,
    FullSourceSimulation.offered, bind_map_left] using law

variable (level : SourceSimulation.Level) (pub : Bytes) (pubFits : pub.length ≤ 75)
    (fits : ∀ pool, blockBound pool (55 + level.val) pub ≤ bound)
    (nonces : Fin count → SourceByteBounds.Nonce) (coins : UtxoSet)
    (raw : After → Bytes) (index : After → Nat)

theorem offered_bound (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell))
    (preQueries postQueries : Nat)
    (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    Pr{let result ← GeneratedBaseBounds.experiment large level pub fits permutations
        (Fintype.mPi (CheckedOfferedTrees.descriptions large level
          (clients large contexts builders publicPre publicPost)))
        (GeneratedBaseBounds.offeredProgram large level pub fits pubFits nonces coins raw index)}[
      BaseClassifierOffered.Accepted (by omega) (KeySampling.idealSecrets permutations) result.1 result.2] ≤
      ByteChainSecurity.securityBound (preQueries + postQueries + 34) :=
  GeneratedBaseBounds.offered_bound large level pub fits pubFits nonces coins raw index permutations
    (clients large contexts builders publicPre publicPost) preQueries postQueries
    (pre_bound large contexts builders publicPre publicPost preQueries preBound)
    (post_bound large contexts builders publicPre publicPost postQueries postBound)

theorem idle_bound (permutations : ProbComp (Equiv.Perm KeyMaterial.Cell))
    (preQueries postQueries : Nat)
    (preBound : ∀ pool, IsTotalQueryBound (publicPre pool) preQueries)
    (postBound : ∀ pool prior released, IsTotalQueryBound (publicPost pool prior released) postQueries) :
    Pr{let result ← GeneratedBaseBounds.experiment large level pub fits permutations
        (Fintype.mPi (clients large contexts builders publicPre publicPost))
        (GeneratedBaseBounds.idleProgram large level pub fits pubFits nonces coins raw index)}[
      BaseClassifierOffered.Accepted (by omega) (KeySampling.idealSecrets permutations) result.1 result.2] ≤
      ByteChainSecurity.securityBound (preQueries + postQueries + 23) :=
  GeneratedBaseBounds.idle_bound large level pub fits pubFits nonces coins raw index permutations
    (clients large contexts builders publicPre publicPost) preQueries postQueries
    (pre_bound large contexts builders publicPre publicPost preQueries preBound)
    (fun publicKey description present prior =>
      post_bound large contexts builders publicPre publicPost postQueries postBound publicKey description present prior none)

end PQSBImprove.Security.GeneratedClientFamilies

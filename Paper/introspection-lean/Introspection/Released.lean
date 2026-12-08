import Introspection.Security

namespace Introspection.Released
open Protocol Transcript Security

/-- A successful complete response has distinct marked signatures on a
    collision-free trace. This property is independent of the puzzle table. -/
theorem distinct (slots : List (List (Attempt N S))) (out : List (N × S))
    (hc : NoColl (sign slots).virtualRun.2) (hr : (sign slots).virtualRun.1 = some out) :
    (out.map Prod.snd).Nodup := by
  induction slots generalizing out with
  | nil => simp [sign,SignTree.virtualRun] at hr; subst out; exact List.Pairwise.nil
  | cons slot slots ih =>
    simp only [sign,virtual_bind] at hc hr
    cases hs : (scanSlot slot).virtualRun.1 with
    | none => simp [hs,SignTree.virtualRun] at hr
    | some p =>
      cases ht : (sign slots).virtualRun.1 with
      | none => simp [hs,virtual_bind,ht,SignTree.virtualRun] at hr
      | some ps =>
        simp [hs,virtual_bind,ht,SignTree.virtualRun] at hr
        subst out
        simp only [hs,virtual_bind,ht,SignTree.virtualRun,List.append_nil,NoColl,
          List.pairwise_append] at hc
        apply List.nodup_cons.mpr
        refine ⟨?_,ih ps hc.2.1 ht⟩
        intro hm
        obtain ⟨q,hq,he⟩ := List.mem_map.mp hm
        obtain ⟨x,hx,ex,bx⟩ := slot_marked _ _ hs
        obtain ⟨y,hy,ey,by'⟩ := returned_marked _ _ ht _ hq
        have hxy : x.sig = y.sig := (congrArg Prod.snd ex).trans (he.symm.trans (congrArg Prod.snd ey).symm)
        have := (hc.2.2 _ hx _ hy hxy).1
        simp_all

theorem length (slots : List (List (Attempt N S))) (out : List (N × S))
    (h : (sign slots).virtualRun.1 = some out) : out.length = slots.length := by
  induction slots generalizing out with
  | nil => simp [sign,SignTree.virtualRun] at h; simp [← h]
  | cons slot slots ih =>
    simp only [sign,virtual_bind] at h
    cases hs : (scanSlot slot).virtualRun.1 with
    | none => simp [hs,SignTree.virtualRun] at h
    | some p =>
      cases ht : (sign slots).virtualRun.1 with
      | none => simp [hs,virtual_bind,ht,SignTree.virtualRun] at h
      | some ps =>
        simp [hs,virtual_bind,ht,SignTree.virtualRun] at h
        simp [← h,ih ps ht]

theorem verified_coords (v : K → N → S → Bool) (keys : List K) (out : List (N × S))
    (h : verifies v keys out = true) :
    out.length = keys.length ∧ ∀ i (hi : i < keys.length),
      ∃ p, out[i]? = some p ∧ v keys[i] p.1 p.2 = true := by
  induction keys generalizing out with
  | nil => cases out <;> simp_all [verifies]
  | cons key keys ih =>
    cases out with
    | nil => simp [verifies] at h
    | cons p ps =>
      obtain ⟨hp,hs⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨hl,hv⟩ := ih ps hs
      refine ⟨by simp [hl],?_⟩
      intro i hi
      cases i with
      | zero => exact ⟨p,rfl,hp⟩
      | succ i => simpa using hv i (by simpa using hi)

theorem output_issued [DecidableEq M] [DecidableEq S] (w : Execution K M N S k)
    (v : K → N → S → Bool) (hw : w.reused v) (hk : 0 < k) :
    ∃ ps, (sign w.data).virtualRun.1 = some ps ∧ w.trace.released = some ps ∧
      w.trace.output.2 = ps ∧ (ps.map Prod.snd).Nodup := by
  have hwin := hw.1
  have hno := hw.2.2
  have hverify : verifies v (List.ofFn w.keys) w.trace.output.2 = true := by
    unfold Execution.simWin simulatedGame at hwin
    unfold Execution.trace run
    cases hp : (observe w.adv w.background).1 <;>
      simp only [hp,wins,Bool.and_eq_true] at hwin ⊢ <;> exact hwin.1.2
  obtain ⟨hlen,hv⟩ := verified_coords v _ _ hverify
  have get (i : Fin k) : ∃ p, w.trace.output.2[i.val]? = some p ∧
      w.trace.released.bind (fun ps => ps[i.val]?) = some p := by
    obtain ⟨p,hp,hgood⟩ := hv i.val (by simpa using i.isLt)
    refine ⟨p,hp,?_⟩
    by_contra hn
    exact hno ⟨i,p,hp,by simpa using hgood,hn⟩
  obtain ⟨p,_,hissued⟩ := get ⟨0,hk⟩
  cases hr : w.trace.released with
  | none => simp [hr] at hissued
  | some ps =>
    have hsign : (sign w.data).virtualRun.1 = some ps := by
      unfold Execution.trace run at hr
      cases hp : (observe w.adv w.background).1 <;> simp_all
    refine ⟨ps,hsign,rfl,?_,distinct _ _ (Classical.not_not.mp hw.2.1) hsign⟩
    apply List.ext_getElem (by simpa [Execution.data] using hlen.trans (by
      simpa [Execution.data] using (length _ _ hsign).symm))
    intro i hout hps
    have hik : i < k := by simpa [hlen] using hout
    obtain ⟨z,hz,hz'⟩ := get ⟨i,hik⟩
    rw [hr] at hz'
    change ps[i]? = some z at hz'
    exact Option.some.inj (by simpa only [List.getElem?_eq_getElem hout,List.getElem?_eq_getElem hps] using hz.trans hz'.symm)

end Introspection.Released

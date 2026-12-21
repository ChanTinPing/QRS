module

public import TrueFourCycleNativeScopedInvokeCapacity
public import TrueFourCycleNativeUniqueTypeOwner
public import TrueFourCycleNativeScopedConeFresh
@[expose] public section

/-! Actual clean scoped reads of one *type* have one logical
owner regardless of X/Y/W replica. This is stronger than the
physical-key injectivity needed only for stopping before alias. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open AnnotatedProgram
open scoped List
open AnnotatedProgram
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}

set_option maxHeartbeats 3600000 in
theorem actual_clean_mixed_history_unique_type_owner_arbitrary_priorities
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (D : ℕ)
    (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (hLen : 0<B)
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed)
    (hWord : ∀ J∈Js,J.root.history.back=[] ∧ J.root.parent=none)
    (hCap : ∀ J∈Js,D+J.root.history.back.length≤B)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    {xs : List (Action (Call Root g os B) (Address Root g os B))}
    (hPref : xs<+:mixedTrace (actualPresentation Root g os B hinit) D Js)
    (hClean : extraSnapshot (actualPresentation Root g os B hinit) seed seen xs=∅)
    (p q : ScopeKeys g os B ban Rep) {d e : Action (Call Root g os B) (Address Root g os B)}
    (hd : d∈xs) (he : e∈xs)
    (hD : isScopedCatalogRead seed ban p d) (hE : isScopedCatalogRead seed ban q e)
    (hSame : (scopedReplayClockPhysical ban p).1=(scopedReplayClockPhysical ban q).1) :
    p.1=q.1 := by
  classical
  let P := actualPresentation Root g os B hinit
  let J := Js
  have hPref' : xs<+:mixedTrace P D J := hPref
  let roots : Set (Call Root g os B) := {c | ∃ j∈J,j.root=c}
  have hMapped (j : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hj : j∈J) :
      (physicalCall j.root).focus⊆seed ∧
      (j.root.history.back=[] ∧ j.root.parent=none) ∧ D+j.root.history.back.length≤B := by
    exact ⟨hRoot j hj,hWord j hj,hCap j hj⟩
  have hOnRoot (c : Call Root g os B) (hc : c∈roots) : (physicalCall c).focus⊆seed := by
    obtain ⟨j,hj,rfl⟩ := hc
    exact (hMapped j hj).1
  have hSeen (j : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hj : j∈J) :
      coversFocus seen (P.data j.root).focus := by
    intro a ha
    have hA : a∈within seen g.toFinset := hAll.symm ▸ (hMapped j hj).1 ha
    exact (Finset.mem_filter.mp hA).2
  obtain ⟨tail,ht⟩ := hPref'
  have hChron := (ht ▸ mixedTrace_chronology P D J seen hSeen).prefix P
  have hCa := (ht ▸ mixedTrace_causal P D J (roots,∅) (fun j hj=>⟨j,hj,rfl⟩)).prefix
  have hPref'' : xs<+:mixedTrace P D J := ⟨tail,ht⟩
  obtain ⟨hMem,hLocalP,_,hLocalCa⟩ := actual_mixed_prefix_cut_blocks P D J hPref'' seen
    (fun j=>hSeen _ (List.getElem_mem j.isLt))
  let parts := cutMixedJobBlocks P D J xs.length
  have hSub (j : Fin J.length) : parts j⊆xs := fun a ha=>(hMem a).mpr ⟨j,ha⟩
  have hDepth (j : Fin J.length) (c : Call Root g os B) (o : Address Root g os B)
      (hm : Action.invoke c o∈parts j) : c.history.back.length<B :=
    actual_timed_invoked_caller_within_history_capacity J[j.val].get D J[j.val].root J[j.val].cutoff
      (hMapped _ (List.getElem_mem j.isLt)).2.2 ((hLocalP j).subset hm)
  obtain ⟨c,o,_,rfl,hp⟩ := hD
  obtain ⟨c',o',_,rfl,hq⟩ := hE
  obtain ⟨i,hi⟩ := (hMem _).mp hd
  obtain ⟨j,hj⟩ := (hMem _).mp he
  have hpI := hMapped _ (List.getElem_mem i.isLt)
  have hpJ := hMapped _ (List.getElem_mem j.isLt)
  have hpRaw := (congrArg (scopedReplayClockPhysical ban) hp).trans
    (predictableScopedReplayClock_physical seed ban o p.2)
  have hqRaw := (congrArg (scopedReplayClockPhysical ban) hq).trans
    (predictableScopedReplayClock_physical seed ban o' q.2)
  have hType : o.2=o'.2 :=
    (congrArg Prod.fst hpRaw).symm.trans (hSame.trans (congrArg Prod.fst hqRaw))
  have hEq := (actual_old_equal_raw_keys_have_equal_predictable_keys hinit hChron hCa
    (hSub i) (hSub j) hCanon hAll hOnRoot ban hBan hClean
    J[i.val].root J[j.val].root hpI.1 hpJ.1 hpI.2.1 hpJ.2.1
    (hLocalCa i) (hLocalCa j) hLen (hDepth i) (hDepth j) hi hj () ()).mpr
      (congrArg (fun T=>(T,())) hType)
  calc
    p.1 = (predictableScopedReplayClock seed ban o p.2).1 := congrArg Prod.fst hp
    _ = (predictableScopedReplayClock seed ban o ()).1 := rfl
    _ = (predictableScopedReplayClock seed ban o' ()).1 := congrArg Prod.fst hEq
    _ = (predictableScopedReplayClock seed ban o' q.2).1 := rfl
    _ = q.1 := (congrArg Prod.fst hq).symm



end
end JSP960.TrueFourCycle


module

public import TrueFourCycleNativeGeometryLateScopeKernel
public import TrueFourCycleNativeScopedInvokeCapacity
@[expose] public section

/-! A selected late set of full occurrence lanes is admitted to
the exact product cell by the genuine chart, at any finite depth.
A read in a branch cannot enter a late lane by an eager candidate:
its predictable logical origin is already fixed before asking. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open AnnotatedProgram
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} [Fintype Rep] {g : Graph} {os : List Offer} {B : ℕ}

theorem actual_local_read_avoids_every_untouched_complete_scope
    (hinit : ∀ T∈os,Eligible g T)
    {seed : Finset Edge} {seen : Finset ℕ}
    {xs ys : List (Action (Call Root g os B) (Address Root g os B))}
    {roots : Set (Call Root g os B)}
    (h : Chronology (actualPresentation Root g os B hinit) seen xs)
    (hc : Causal nextCall (roots,∅) xs) (hSub : ys⊆xs)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoots : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (ban : Finset Offer) (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hClean : extraSnapshot (actualPresentation Root g os B hinit) seed seen xs=∅)
    (r : Call Root g os B) (hr : (physicalCall r).focus⊆seed)
    (hWord : r.history.back=[] ∧ r.parent=none)
    (hLocal : Causal nextCall ({r},∅) ys)
    (hB : 0<B) (hDepth : ∀ c o,Action.invoke c o∈ys → c.history.back.length<B)
    (late : Finset (HostEdge g))
    (hUnt : ∀ e∈late,¬oldTouchedConePort (actualPresentation Root g os B hinit) seed {r} ys e.val)
    {q : ScopeKeys g os B ban Rep} {e : Action (Call Root g os B) (Address Root g os B)}
    (he : e∈ys) (hAsk : isScopedCatalogRead seed ban q e) :
    q∈outsideLateScopes ban late := by
  classical
  obtain ⟨c,o,_,rfl,hQ⟩ := hAsk
  by_cases hO : o.2.val∈ban
  · rw [hQ]
    simp [outsideLateScopes,predictableScopedReplayClock,hO]
  · obtain ⟨p,hP,hTouch,_,_⟩ := actual_old_offcore_clock_has_predictable_origin hinit h hc hSub
      hCanon hAll hRoots ban hBan hClean r hr hWord hLocal hB hDepth he hO
    have hNot : p∉late := fun h=>hUnt p h hTouch
    rw [hQ]
    simp [outsideLateScopes,predictableScopedReplayClock,hO,hP,hNot]

set_option maxHeartbeats 3200000 in
theorem actual_stopped_geometry_keeps_late_complete_scopes
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call Root g os B) Rep))
    (hLen : 0<B)
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed)
    (hWord : ∀ J∈Js,J.root.history.back=[] ∧ J.root.parent=none)
    (hCap : ∀ J∈Js,D+J.root.history.back.length≤B)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (x : ScopeKeys g os B ban Rep→ℝ) (late : Finset (HostEdge g)) :
    let P := actualPresentation Root g os B hinit
    let U := scopedTimedHistory seed ban D Js
    let good := fun xs=>extraSnapshot P seed seen xs=∅
    let G := U.stopAtMarkerGuard (sequenceGuard good) []
    let xs := (G.run x).1
    let J := Js.map (fromScopedStage seed ban x)
    let parts := cutMixedJobBlocks P D J xs.length
    (∀ j : Fin J.length,∀ e∈late,
      ¬oldTouchedConePort P seed {J[j.val].root} (parts j) e.val) →
      ∀ q∈(G.readProgram.run x).1,q∈outsideLateScopes ban late := by
  classical
  intro P U good G xs J parts hUnt q hq
  let guard := sequenceGuard good
  let roots : Set (Call Root g os B) := {c | ∃ j∈J,j.root=c}
  have hMapped (j : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hj : j∈J) :
      (physicalCall j.root).focus⊆seed ∧
      (j.root.history.back=[] ∧ j.root.parent=none) ∧ D+j.root.history.back.length≤B := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hj
    exact ⟨hRoot u hu,hWord u hu,hCap u hu⟩
  have hOnRoot (c : Call Root g os B) (hc : c∈roots) : (physicalCall c).focus⊆seed := by
    obtain ⟨j,hj,rfl⟩ := hc
    exact (hMapped j hj).1
  have hSeen (j : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hj : j∈J) :
      coversFocus seen (P.data j.root).focus := by
    intro a ha
    have hA : a∈within seen g.toFinset := hAll.symm ▸ (hMapped j hj).1 ha
    exact (Finset.mem_filter.mp hA).2
  have hPref : xs<+:mixedTrace P D J :=
    (scopedTimedHistory_run_is_actual_mixed hinit seed ban D Js x) ▸ U.markerGuard_run_is_prefix guard x []
  have hCopy := hPref
  obtain ⟨tail,ht⟩ := hCopy
  have hChron := (ht ▸ mixedTrace_chronology P D J seen hSeen).prefix P
  have hCa := (ht ▸ mixedTrace_causal P D J (roots,∅) (fun j hj=>⟨j,hj,rfl⟩)).prefix
  have hClean0 : good [] := by
    simp [good,extraSnapshot,timelineVisits,advance,hAll,firstIntroductions,listedBirthEdges]
  have hClean : good xs := by
    simpa only [List.nil_append] using U.markerGuard_all_available_prefixes_good good x [] hClean0
      (show xs<+:(G.run x).1 from ⟨[],by simp [xs]⟩)
  obtain ⟨hMem,hPartPre,_,hPartCa⟩ := actual_mixed_prefix_cut_blocks P D J hPref seen
    (fun j=>hSeen _ (List.getElem_mem j.isLt))
  have hAsks : AllAsks (isScopedCatalogRead seed ban) G :=
    (scopedTimedHistory_allAsks seed ban D Js).markerGuard guard []
  obtain ⟨e,he,hAsk⟩ := hAsks.has_event_of_read x hq
  obtain ⟨i,hi⟩ := (hMem e).mp he
  have hSub (j : Fin J.length) : parts j⊆xs := fun a ha=>(hMem a).mpr ⟨j,ha⟩
  have hiData := hMapped _ (List.getElem_mem i.isLt)
  have hDepth (c : Call Root g os B) (o : Address Root g os B)
      (hm : Action.invoke c o∈parts i) : c.history.back.length<B :=
    actual_timed_invoked_caller_within_history_capacity J[i.val].get D J[i.val].root J[i.val].cutoff
      hiData.2.2 ((hPartPre i).subset hm)
  exact actual_local_read_avoids_every_untouched_complete_scope hinit hChron hCa (hSub i) hCanon hAll hOnRoot
    ban hBan hClean J[i.val].root hiData.1 hiData.2.1 (hPartCa i) hLen hDepth late (hUnt i) hi hAsk

end
end JSP960.TrueFourCycle


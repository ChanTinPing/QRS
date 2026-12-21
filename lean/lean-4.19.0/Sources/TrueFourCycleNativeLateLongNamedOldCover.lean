module

public import TrueFourCycleNativeLateActualMatchedChart
public import TrueFourCycleNativeLateScaffoldRowsProjection
@[expose] public section

/-! The first rejected external offer has a decoded old-parent
cover even when the effective pivotal coordinate is a named face.
No new private stem and no free label for the rejected offer
are needed in this named branch. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open JSP960.BookPrivateCavity AnnotatedProgram Set
open JSP960.BookSingleSurvival.CompetitionCones
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B n m d : ℕ}

set_option maxHeartbeats 14000000 in
theorem actual_long_stopped_exterior_has_old_only_cover
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban offers : Finset Offer)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hN : ∀ e∈g.toFinset,e.2<n)
    (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hPos : 0<seed.card) (hSparse : ∀ U,(within U seed).card≤2*U.card)
    (hInitial : seen.card≤2*seed.card)
    (fallback : HostEdge g)
    (q : ℕ) (hQ : q≤B)
    (Js : List (ScopedStage Root g os B Bool))
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[])
    (x : ScopeKeys g os B ban Bool→ℝ) :
    let P := actualPresentation Root g os B hinit
    let good := fun xs=>extraSnapshot P seed seen xs=∅
    let U := scopedCatalogueAnswerHistory catalog seed ban q Js
    let V := U.stopAtMarkerGuard (sequenceGuard good) []
    let old := (V.run x).1
    ∀ mark,(V.run x).2=.inr mark →
    ∃ (b : ℕ) (code : CappedShapeCode n seed.card b 0 1 19)
      (F : LabelledPlane PhysicalShapeNode) (M X : Finset Edge),
      b≤19*(q+1) ∧ M.card≤19 ∧
      decodeCappedShape seed seen code=some (F,M,X) ∧
      X.card=seed.card+1+2*(b+1) ∧ X⊆g.toFinset ∧
      (∃ H : Chronology P seen old,
        let hs : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
        let hh (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
          fun e he=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
        let log := H.birthLog P hh hCanon hs
        retainedPhysicalBirthRows log M=F.visibleBirthList.toFinset ∧ M⊆log.ordinary ∧
        F.decodedScaffold seed ∅=preplantRetainedPairs log (log.retainedBirths M) ∧
        b=(log.retainedBirths M).card ∧
        log.extra=∅ ∧
        extraSnapshot P seed seen old=∅) ∧
      let z := lateDecodedSeen seen F
      let core := F.decodedScaffold seed ∅
      within z g.toFinset=core ∧ seed⊆core ∧
      Chronology P z old ∧ extraSnapshot P core z old=∅ := by
  classical
  intro P good U V old mark hFail
  let J' := Js.map (fromScopedStage seed ban x)
  let roots := {r | ∃ j∈Js,j.root=r}
  have hAt (j : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hj : j∈J') :
      j.root∈roots ∧ (physicalCall j.root).focus⊆seed ∧ j.root.history.back=[] := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
    exact ⟨⟨a,ha,rfl⟩,(hRoot a ha).1,(hRoot a ha).2⟩
  have hRoots : ∀ j∈roots,(physicalCall j).focus⊆seed := by
    rintro j ⟨a,ha,rfl⟩
    exact (hRoot a ha).1
  have hSeen : ∀ j∈J',coversFocus seen (P.data j.root).focus := by
    intro j hj₀ e he
    have hh : e∈within seen g.toFinset := hAll.symm ▸ (hAt j hj₀).2.1 he
    exact (Finset.mem_filter.mp hh).2
  have hWord : ∀ j∈J',(physicalCall j.root).focus⊆seed ∧ j.root.history.back=[] :=
    fun j hj₀=>(hAt j hj₀).2
  have hLog : (U.run x).1=mixedTrace P q J' := by
    change (U.run x).1=mixedTrace (actualPresentation Root g os B hinit) q
      (Js.map (fromScopedStage seed ban x))
    unfold U
    rw [←scopedTimedHistory_run_is_actual_mixed hinit seed ban q Js x,
      ←scopedCatalogueHistory_native seed ban q Js,←scoped_catalogue_answer_history_erase catalog seed ban q Js,
      mapOutcome_run]
  obtain ⟨hPref,hG⟩ := marker_guard_comes_from_actual_prefix (sequenceGuard good) x [] U mark hFail
  change old++[mark]<+:(U.run x).1 at hPref
  rw [hLog] at hPref
  have hDirty : extraSnapshot P seed seen (old++[mark])≠∅ := by
    simpa only [good,sequenceGuard,List.nil_append,decide_eq_true_eq] using hG
  have hEmpty0 : good [] := by
    simp [good,P,extraSnapshot,timelineVisits,advance,hAll,firstIntroductions,listedBirthEdges]
  have hCle : extraSnapshot P seed seen old=∅ :=
    U.markerGuard_all_available_prefixes_good good x [] hEmpty0 List.prefix_rfl
  have hCh₀ := mixedTrace_chronology P q J' seen hSeen
  have hCa₀ := mixedTrace_causal P q J' (roots,∅) (fun j hj₀=>(hAt j hj₀).1)
  obtain ⟨later,hLater⟩ := hPref
  have hCh : Chronology P seen (old++[mark]) := (hLater ▸ hCh₀).prefix P
  have hCa : Causal nextCall (roots,∅) old :=
    ((hLater ▸ hCa₀).prefix (ys:=later)).prefix (ys:=[mark])
  let hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
    fun e he=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
  let S : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
  have hHere : old<+:(old++[mark]) := ⟨[mark],rfl⟩
  have hDepth : ∀ (h : Chronology P seen old) (R : Finset Edge),
      ((h.birthLog P hHost hCanon S).asResourceForest.retain R).card≤R.card*(q+1) := by
    intro h R
    have hBounds := actual_old_prefix_and_declared_markers_have_local_bounds hinit seed seen q J'
      hSeen hWord (old++[mark]) ⟨later,hLater⟩ []
    simp only [List.flatMap_nil,List.append_nil] at hBounds
    have hB (c : Call Root g os B) (o : Address Root g os B) (hc : Action.invoke c o∈old) :=
      hBounds old hHere c o hc
    exact actual_clean_static_ancestry_depth_from_calls hinit seed seen ban old roots h hCa hCanon hAll
      hRoots hBan hCle (fun c o hc=>(hB c o hc).2) (fun c o hc=>(hB c o hc).1)
      (fun c o hc=>(hB c o hc).2.trans_le hQ) R
  obtain ⟨z,b,code,F,marks,X,_,hz,hB,hDec,hX,hSub,_,hRowsOld,hNew⟩ :=
    actual_stopped_exterior_capture_exact_old_frontier_with_birthlog hinit seed seen ban q hQ J' hSeen hWord
      old (hHere.trans ⟨later,hLater⟩) mark hCh hCanon hN hAll hPos hBan offers 2 hSparse hInitial
      fallback [] 0 (Nat.zero_le _) (fun h=>False.elim ((Nat.lt_irrefl 0) h)) hCle hDirty hDepth
  cases z with
  | some z => simp at hz
  | none =>
    obtain ⟨H,hRows,hBirth,hOwn,hMark,hZero⟩ := hRowsOld
    have hCore := decoded_clean_chart_scaffold_from_exact_old_rows _ marks F hRows
    refine ⟨b,code,F,marks,X,by simpa using hB,by simpa using hMark,hDec,hX,hSub,
      ⟨H,hRows.symm,hOwn,hCore,hBirth,hZero,hCle⟩,hNew⟩

end
end JSP960.TrueFourCycle

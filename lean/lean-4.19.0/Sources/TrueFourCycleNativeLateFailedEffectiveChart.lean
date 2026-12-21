module

public import TrueFourCycleNativeLateExactRejectedChart
public import TrueFourCycleNativeLateThreeRootLanes
@[expose] public section

/-! A positive effective brace and a failed old six-phase geometry
stop give one simultaneous certificate. The rejected candidate is
literal; the decoded early scaffold includes the marked old
resources but not the crossing spokes; both active routes use the
same effective tape as the score, without any redraw. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open JSP960.BookPrivateCavity AnnotatedProgram Set
open scoped List BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m d n : ℕ}

set_option maxHeartbeats 7800000 in
theorem actual_failed_old_six_stop_chart_and_both_effective_lanes
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban offers : Finset Offer)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hN : ∀ e∈g.toFinset,e.2<n)
    (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hPos : 0<seed.card) (a : ℕ) (hSparse : ∀ V,(within V seed).card≤a*V.card)
    (hInitial : seen.card≤2*seed.card)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (u : EffectiveScopedBase g os B ban) (q : ℕ) (hCap : q≤B)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (hFocus : ∀ j,(physicalCall (r j)).focus⊆seed)
    (hStart : ∀ j,(r j).history.back=[])
    (hSup : ∀ j,supportedFocus (r j)) (x : ScopeKeys g os B ban Bool→ℝ) :
    let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
    let num := groupedClockOrdinal raw phys localOrd
    let Js := sixGroupedPhysicalStages phys (raw u) r t
    let P := actualPresentation Root g os B hinit
    let good := fun xs=>extraSnapshot P seed seen xs=∅
    let V := (scopedCatalogueAnswerHistory catalog seed ban q Js).stopAtMarkerGuard (sequenceGuard good) []
    let old := (V.run x).1
    let f (j : Fin 3) := routedBraceScore ban num q (r j) (t j)
    let ch := masterScoreSelector x
    let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    ∀ mark,(V.run x).2=.inr mark →
    ∀ M : Finset Edge,M⊆ordinaryPhysicalSnapshot P seed seen old →
    (∀ j s,¬RawReach (ch s∘key) cat next q (.inl (r j)) (t j)) →
    activePassiveBrace (num u) (f 0) (f 1) (f 2) (ordinalMasterTape num x)≠0 →
    (∃ (c : Call Root g os B) (o : Address Root g os B) (b : ℕ)
      (code : CappedShapeCode n seed.card b 0 1 ((2*a+15)*1+M.card))
      (F : LabelledPlane PhysicalShapeNode) (marks X : Finset Edge),
      mark=Action.invoke c o ∧ b≤((2*a+15)*1+M.card)*(q+1) ∧
      (visit P c o).third∉advance P seen old ∧ decodeCappedShape seed seen code=some (F,marks,X) ∧
      M⊆marks ∧ X.card=seed.card+1+2*(b+1) ∧ X⊆g.toFinset ∧
      (∃ H₀ : Chronology P seen old,
        let S : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
        let hh (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
          fun z hz=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) z (mem_faceEdges.mp hz))
        F.visibleBirthList.toFinset=retainedPhysicalBirthRows (H₀.birthLog P hh hCanon S) marks) ∧
      let W := lateDecodedSeen seen F
      let core := F.decodedScaffold seed ∅
      within W g.toFinset=core ∧ seed⊆core ∧
      Chronology P W old ∧ extraSnapshot P core W old=∅) ∧
    declaredScoredLane hinit seed ban u q q
      (ch (scopedFullSelector num (num u) false)) (ch (scopedFullSelector num (num u) true)) (r 0) (t 0) ∧
    ∃ j : Fin 3,j≠0 ∧ declaredScoredLane hinit seed ban u q q
      (ch (scopedPrefixSelector num ((num u).val+1))) (ch (scopedPrefixSelector num (num u).val)) (r j) (t j) := by
  classical
  intro raw num Js P good V old f ch cat next key mark hFail M hM hRaw hNon
  have hLanes := actual_induced_core_three_root_brace_declared_lanes hinit ban seed seen hAll hBan
    x num (num u) q hCap r t hFocus hStart hSup hRaw hNon
  have hPaid :
      declaredScoredLane hinit seed ban u q q
        (ch (scopedFullSelector num (num u) false)) (ch (scopedFullSelector num (num u) true)) (r 0) (t 0) ∧
      ∃ j : Fin 3,j≠0 ∧ declaredScoredLane hinit seed ban u q q
        (ch (scopedPrefixSelector num ((num u).val+1))) (ch (scopedPrefixSelector num (num u).val)) (r j) (t j) := by
    simpa only [Equiv.symm_apply_apply] using hLanes
  refine ⟨?_,hPaid⟩
  let U := scopedCatalogueAnswerHistory catalog seed ban q Js
  let J := Js.map (fromScopedStage seed ban x)
  have hJobs : J=List.ofFn (sixScopedPhysicalJob seed ban phys (raw u) r t x) :=
    six_grouped_jobs_eq_physical_jobs seed ban phys (raw u) r t x
  let roots := range r
  have hAt (j : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hj : j∈J) :
      j.root∈roots ∧ (physicalCall j.root).focus⊆seed ∧ j.root.history.back=[] := by
    rw [hJobs] at hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    exact ⟨⟨sixSelectorRoot i,rfl⟩,hFocus _,hStart _⟩
  have hRoots : ∀ j∈roots,(physicalCall j).focus⊆seed := by
    rintro _ ⟨i,rfl⟩
    exact hFocus i
  have hSeen : ∀ j∈J,coversFocus seen (P.data j.root).focus := by
    intro j hj e he
    have hh : e∈within seen g.toFinset := hAll.symm ▸ (hAt j hj).2.1 he
    exact (Finset.mem_filter.mp hh).2
  have hWord : ∀ j∈J,(physicalCall j.root).focus⊆seed ∧ j.root.history.back=[] :=
    fun j hj=>(hAt j hj).2
  have hLog : (U.run x).1=mixedTrace P q J := by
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
  have hCh₀ := mixedTrace_chronology P q J seen hSeen
  have hCa₀ := mixedTrace_causal P q J (roots,∅) (fun j hj=>(hAt j hj).1)
  obtain ⟨later,hLater⟩ := hPref
  have hCh : Chronology P seen (old++[mark]) := (hLater ▸ hCh₀).prefix P
  have hCa : Causal nextCall (roots,∅) old :=
    ((hLater ▸ hCa₀).prefix (ys:=later)).prefix (ys:=[mark])
  let hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
    fun e he=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
  let S : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
  have hDepth : ∀ (h : Chronology P seen old) (R : Finset Edge),
      ((h.birthLog P hHost hCanon S).asResourceForest.retain R).card≤R.card*(q+1) := by
    intro h R
    have hBounds := actual_old_prefix_and_declared_markers_have_local_bounds hinit seed seen q J
      hSeen hWord (old++[mark]) ⟨later,hLater⟩ []
    simp only [List.flatMap_nil,List.append_nil] at hBounds
    have hHere : old<+:(old++[mark]) := ⟨[mark],rfl⟩
    have hB (c : Call Root g os B) (o : Address Root g os B) (hc : Action.invoke c o∈old) :=
      hBounds old hHere c o hc
    exact actual_clean_static_ancestry_depth_from_calls hinit seed seen ban old roots h hCa hCanon hAll
      hRoots hBan hCle (fun c o hc=>(hB c o hc).2) (fun c o hc=>(hB c o hc).1)
      (fun c o hc=>(hB c o hc).2.trans_le hCap) R
  exact first_additional_extra_chart_exact_rejected_marker P hHost seed seen old mark hCh hCanon hN hAll
    hPos offers a hSparse hInitial M hM hCle hDirty q hDepth

end
end JSP960.TrueFourCycle

module

public import TrueFourCycleNativeConcretePhysicalMarks
public import TrueFourCycleNativeAugmentedExactCrossing
@[expose] public section

/-! One bounded first-extra chart keeps the already paid old cut
marks and both active effective ancestry blocks. The extra marks
remain literal ordinary resources of the stopped geometry; this
does not treat the appended effective block as a timed real sweep. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation InvocationProgram
open scoped List
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B n : ℕ}

set_option maxHeartbeats 4500000 in
theorem all_existing_old_marks_in_paired_actual_first_extra_chart
    (hinit : ∀ T∈os,Eligible g T) (seed : Finset Edge) (seen : Finset ℕ)
    (ban offers : Finset Offer) (hAll : within seen g.toFinset=seed)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hN : ∀ e∈g.toFinset,e.2<n)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hPos : 0<seed.card) (a : ℕ) (hSparse : ∀ U,(within U seed).card≤a*U.card)
    (hInitial : seen.card≤2*seed.card) (D : ℕ) (hD : D≤B)
    (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (hSeen : ∀ J∈Js,coversFocus seen (physicalCall J.root).focus)
    (hJs : ∀ J∈Js,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[])
    (roots : Set (Call Root g os B)) (hRoots : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (old : CatalogTape Root g os B)
    (hOld : old<+:mixedTrace (actualPresentation Root g os B hinit) D Js)
    (hCa : Causal nextCall (roots,∅) old)
    (markers : List (DeclaredMarkerBlock (Root:=Root) (g:=g) (os:=os) (B:=B) hinit seed D))
    (hStart : ∀ m∈markers,m.start∈roots)
    (M : Finset Edge)
    (hM : M⊆ordinaryPhysicalSnapshot (actualPresentation Root g os B hinit) seed seen old)
    (hOldClean : extraSnapshot (actualPresentation Root g os B hinit) seed seen old=∅)
    (hExtra : extraSnapshot (actualPresentation Root g os B hinit) seed seen
      (old++markers.flatMap DeclaredMarkerBlock.actions)≠∅) :
    ∃ (boundary : CatalogTape Root g os B) (b j u : ℕ)
      (code : CappedShapeCode n seed.card b j u ((2*a+15)*1+M.card))
      (F : LabelledPlane PhysicalShapeNode) (marks X : Finset Edge),
      boundary<+:old++markers.flatMap DeclaredMarkerBlock.actions ∧
      old<+:boundary ∧ j=0 ∧ u=1 ∧ b≤((2*a+15)*1+M.card)*(D+1) ∧ M⊆marks ∧
      marks.card≤(2*a+15)*1+M.card ∧ decodeCappedShape seed seen code=some (F,marks,X) ∧
      X.card=seed.card+1+2*(b+1) ∧ X⊆g.toFinset := by
  classical
  let P := actualPresentation Root g os B hinit
  let xs := old++markers.flatMap DeclaredMarkerBlock.actions
  let hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset := fun e he=>
    List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
  let hSeed : seed⊆within seen g.toFinset := hAll ▸ Finset.Subset.refl _
  have hPre : Chronology P seen old := by
    obtain ⟨tail,hTail⟩ := hOld
    exact (hTail.symm ▸ mixedTrace_chronology P D Js seen hSeen).prefix P
  obtain ⟨hFullCh,hFullCa⟩ := actual_append_declared_marker_blocks_chronological hinit seed seen D hAll
    roots old hPre hCa markers hStart
  have hLoc := actual_old_prefix_and_declared_markers_have_local_bounds hinit seed seen D Js
    hSeen hJs old hOld markers
  have hEmpty : (extraSnapshot P seed seen []).card<1 := by
    simp [extraSnapshot,timelineVisits,advance,hAll,firstIntroductions,listedBirthEdges]
  let oldMarks := availablePhysicalCutMarks P seed seen M
  have hOrd p (h : Chronology P seen p) (_hP : p<+:xs) :
      oldMarks p⊆(h.birthLog P hHost hCanon hSeed).ordinary :=
    (available_physical_cut_marks_valid P hHost seed seen M p h hCanon hSeed).2
  obtain ⟨early,late,c,o,hEq,_,H₀,new,hNow,hJ,hK',F,code,X,_,hMarks,hDecoder,hCard,hSub⟩ :=
    chronological_capped_geometry_with_exact_active_crossing P hHost seed seen xs hFullCh hCanon hN
      hSeed hPos offers a hSparse hInitial 1 oldMarks M.card
      (fun _=>Finset.card_le_card Finset.inter_subset_left) hOrd hEmpty
      (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hExtra))
  let L := H₀.birthLog P hHost hCanon hSeed
  let z := visit P c o
  let p := edge (z.pivot false) (z.pivot true)
  let marks := L.repairMarks offers ∪ L.cappedExtraMarks z.third new p ∪ oldMarks early
  have hP : early<+:xs := ⟨_,hEq.symm⟩
  have hO : old<+:xs := ⟨_,rfl⟩
  have hOE : old<+:early := by
    rcases List.prefix_or_prefix_of_prefix hO hP with h|h
    · exact h
    · by_cases hLen : early.length=old.length
      · rw [h.eq_of_length hLen]
      · have hMore : early.length<old.length := lt_of_le_of_ne h.length_le hLen
        have hS : early++[Action.invoke c o]<+:xs := ⟨late,by
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using hEq.symm⟩
        have hSO : early++[Action.invoke c o]<+:old := by
          rcases List.prefix_or_prefix_of_prefix hS hO with h'|h'
          · exact h'
          · have h'len := h'.length_le
            simp only [List.length_append,List.length_singleton] at h'len
            rw [h'.eq_of_length (by simp only [List.length_append,List.length_singleton]; omega)]
        obtain ⟨tail,hTail⟩ := hSO
        have hCh : Chronology P seen ((early++[Action.invoke c o])++tail) := hTail.symm ▸ hPre
        have hIncl := extraSnapshot_monotone_append P hHost hCh hCanon hSeed
        have hZero : extraSnapshot P seed seen (early++[Action.invoke c o])=∅ := by
          apply Finset.card_eq_zero.mp
          have hZ := Finset.card_le_card hIncl
          rw [hTail,hOldClean,Finset.card_empty] at hZ
          omega
        rw [hZero,Finset.card_empty] at hNow
        omega
  have hOldMarks : oldMarks early=M :=
    available_physical_cut_marks_retain_earlier_endpoints P seed seen M hOE hM
  have hClean : extraSnapshot P seed seen early=∅ := by
    apply Finset.card_eq_zero.mp
    rw [H₀.extraSnapshot_eq P hHost hCanon hSeed]
    omega
  change Causal nextCall (roots,∅) xs at hFullCa
  have hOldCa : Causal nextCall (roots,∅) early := (hEq ▸ hFullCa).prefix
  have hB (c o) (h : Action.invoke c o∈early) : c.history.back.length<D := (hLoc early hP c o h).2
  have hSize := actual_clean_static_ancestry_depth_from_calls hinit seed seen ban early roots H₀ hOldCa
    hCanon hAll hRoots hBan hClean hB
    (fun c o h=>(hLoc early hP c o h).1) (fun c o h=>(hB c o h).trans_le hD) marks
  have hm : marks.card≤(2*a+15)*1+M.card := hMarks
  have hRet : (L.retainedBirths marks).card≤((2*a+15)*1+M.card)*(D+1) :=
    ((retained_births_card_le_physical_ancestry L marks).trans hSize).trans (Nat.mul_le_mul_right _ hm)
  have hj : L.extra.card=0 := by change L.extra.card<1 at hJ; omega
  have hu : new.card=1 := by change L.extra.card+new.card=1 at hK'; omega
  refine ⟨early,(L.retainedBirths marks).card,L.extra.card,new.card,code,F.mapNodes L.visibleShapeNode,
    marks,X,hP,hOE,hj,hu,hRet,?_,hm,hDecoder,hCard,hSub⟩
  have hIncluded : oldMarks early⊆marks := Finset.subset_union_right
  rwa [hOldMarks] at hIncluded

end
end JSP960.TrueFourCycle


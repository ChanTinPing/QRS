module

public import TrueFourCycleNativeOldPinsPreplanted
public import TrueFourCycleNativeAugmentedChronology
public import TrueFourCycleNativePairedFirstExtraChart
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
theorem old_and_paired_active_ancestries_augmented_first_extra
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
    (oldMarks : CatalogTape Root g os B→Finset Edge) (k : ℕ)
    (hK : ∀ p,(oldMarks p).card≤k)
    (hOrd : let P := actualPresentation Root g os B hinit
      let hH (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
        fun e he=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
      let hS : seed⊆within seen g.toFinset := hAll ▸ Finset.Subset.rfl
      ∀ p (h : Chronology P seen p),p<+:old++markers.flatMap DeclaredMarkerBlock.actions→
        oldMarks p⊆(h.birthLog P hH hCanon hS).ordinary)
    (hExtra : extraSnapshot (actualPresentation Root g os B hinit) seed seen
      (old++markers.flatMap DeclaredMarkerBlock.actions)≠∅) :
    ∃ (boundary : CatalogTape Root g os B) (b j u : ℕ)
      (code : CappedShapeCode n seed.card b j u ((2*a+15)*1+k))
      (F : LabelledPlane PhysicalShapeNode) (marks X : Finset Edge),
      boundary<+:old++markers.flatMap DeclaredMarkerBlock.actions ∧
      j=0 ∧ u=1 ∧ b≤((2*a+15)*1+k)*(D+1) ∧ oldMarks boundary⊆marks ∧
      marks.card≤(2*a+15)*1+k ∧ decodeCappedShape seed seen code=some (F,marks,X) ∧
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
  obtain ⟨early,late,c,o,hEq,_,H₀,new,hJ,hK',F,code,X,_,hMarks,hDecoder,hCard,hSub⟩ :=
    chronological_capped_geometry_with_active_early_marks P hHost seed seen xs hFullCh hCanon hN
      hSeed hPos offers a hSparse hInitial 1 oldMarks k hK hOrd hEmpty
      (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hExtra))
  let L := H₀.birthLog P hHost hCanon hSeed
  let z := visit P c o
  let p := edge (z.pivot false) (z.pivot true)
  let marks := L.repairMarks offers ∪ L.cappedExtraMarks z.third new p ∪ oldMarks early
  have hP : early<+:xs := ⟨_,hEq.symm⟩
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
  have hm : marks.card≤(2*a+15)*1+k := hMarks
  have hRet : (L.retainedBirths marks).card≤((2*a+15)*1+k)*(D+1) :=
    ((retained_births_card_le_physical_ancestry L marks).trans hSize).trans (Nat.mul_le_mul_right _ hm)
  have hj : L.extra.card=0 := by change L.extra.card<1 at hJ; omega
  have hu : new.card=1 := by change L.extra.card+new.card=1 at hK'; omega
  exact ⟨early,_,_,_,code,F.mapNodes L.visibleShapeNode,marks,X,hP,hj,hu,hRet,Finset.subset_union_right,
    hm,hDecoder,hCard,hSub⟩

end
end JSP960.TrueFourCycle


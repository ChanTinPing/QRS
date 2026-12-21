module

public import TrueFourCycleNativeStaticWordsBound
public import TrueFourCycleStoppedExactEarlyCode
public import TrueFourCycleNativeActiveSelectorExtra
@[expose] public section

/-! Decode a true first additional defect on the joint support of
the observed prefix and an appended declared positive ancestry.
The capped support uses the already fixed core, counts exactly
one further physical edge, and has a polynomial number of retained
labels even when the appended branch was not physically run. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B n : ℕ}

set_option maxHeartbeats 3200000 in
theorem actual_bounded_clean_first_extra_chart
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban offers : Finset Offer)
    (hAll : within seen g.toFinset=seed)
    (xs : List (Action (Call Root g os B) (Address Root g os B)))
    (roots : Set (Call Root g os B))
    (H : Chronology (actualPresentation Root g os B hinit) seen xs) (hCa : Causal nextCall (roots,∅) xs)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hN : ∀ e∈g.toFinset,e.2<n)
    (hRoots : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (hPositive : 0<seed.card)
    (a : ℕ) (hSparse : ∀ U,(within U seed).card≤a*U.card)
    (hInitial : seen.card≤2*seed.card) (M : ℕ)
    (hBound : ∀ c o,Action.invoke c o∈xs→c.history.back.length<M)
    (hUntruncated : ∀ c o,Action.invoke c o∈xs→c.history.back.length<B)
    (hBlocks : ∀ p,p<+:xs→∀ c o,Action.invoke c o∈p→∃ r localTrace,
      localTrace⊆p ∧ (physicalCall r).focus⊆seed ∧ r.history.back=[] ∧
      Causal nextCall ({r},∅) localTrace ∧ Action.invoke c o∈localTrace)
    (hExtra : 0<(extraSnapshot (actualPresentation Root g os B hinit) seed seen xs).card) :
    ∃ (b j k : ℕ) (code : CappedShapeCode n seed.card b j k ((2*a+15)*1))
      (F : LabelledPlane PhysicalShapeNode) (marks X : Finset Edge),
      j=0 ∧ k=1 ∧ b≤(2*a+15)*(M+1) ∧ marks.card≤2*a+15 ∧
      decodeCappedShape seed seen code=some (F,marks,X) ∧
      X.card=seed.card+1+2*(b+1) ∧ X⊆g.toFinset := by
  classical
  let P := actualPresentation Root g os B hinit
  let hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset := fun e he=>
    List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
  let hSeed : seed⊆within seen g.toFinset := hAll ▸ Finset.Subset.refl _
  have hStart : (extraSnapshot P seed seen []).card<1 := by
    simp [extraSnapshot,timelineVisits,advance,hAll,firstIntroductions,listedBirthEdges]
  obtain ⟨early,late,c,o,hEq,_,H₀,new,hJ,hK,F,code,X,_,hMarks,hDec,hCard,hSub⟩ :=
    chronological_capped_geometry_with_exact_early P hHost seed seen xs H hCanon hN hSeed hPositive
      offers a hSparse hInitial 1 hStart hExtra
  let L := H₀.birthLog P hHost hCanon hSeed
  let z := visit P c o
  let pivot := edge (z.pivot false) (z.pivot true)
  let marks := L.repairMarks offers ∪ L.cappedExtraMarks z.third new pivot
  let b := (L.retainedBirths marks).card
  have hPre : early<+:xs := ⟨_,hEq.symm⟩
  have hClean : extraSnapshot P seed seen early=∅ := by
    apply Finset.card_eq_zero.mp
    rw [H₀.extraSnapshot_eq P hHost hCanon hSeed]
    omega
  have hOldCa : Causal nextCall (roots,∅) early := (hEq ▸ hCa).prefix
  have hR := actual_clean_static_ancestry_depth_from_calls hinit seed seen ban early roots H₀ hOldCa hCanon hAll
    hRoots hBan hClean (fun c o h=>hBound c o (hPre.subset h)) (hBlocks early hPre)
    (fun c o h=>hUntruncated c o (hPre.subset h)) marks
  have hB : b≤(2*a+15)*(M+1) :=
    ((retained_births_card_le_physical_ancestry L marks).trans hR).trans
      (Nat.mul_le_mul_right _ (by simpa [marks,pivot,z,L] using hMarks))
  have hJ' : L.extra.card<1 := hJ
  have hK' : L.extra.card+new.card=1 := hK
  have hj : L.extra.card=0 := by omega
  have hk : new.card=1 := by omega
  refine ⟨b,L.extra.card,new.card,code,F.mapNodes L.visibleShapeNode,marks,X,hj,hk,hB,?_,hDec,?_,hSub⟩
  · simpa [marks,pivot,z,L] using hMarks
  · simpa [b,marks,pivot,z,L] using hCard

end
end JSP960.TrueFourCycle


module

public import TrueFourCycleNativeLateFrontierDecodeCount
public import TrueFourCycleNativeLateExactRejectedChart
@[expose] public section

/-! The selected endpoint is included at the actual crossing.
Its known word is a function of that chart's visible rows, not
an extra witness chosen after conditioning on the host. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B n : ℕ}

set_option maxHeartbeats 6100000 in
theorem true_rejected_chart_includes_and_decodes_enrolled_frontier
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (D : ℕ) (hD : D≤B)
    (Js : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (hSeen : ∀ J∈Js,coversFocus seen (physicalCall J.root).focus)
    (hRoots : ∀ J∈Js,(physicalCall J.root).focus⊆seed ∧ J.root.history.back=[])
    (old : CatalogTape Root g os B)
    (hOld : old<+:mixedTrace (actualPresentation Root g os B hinit) D Js)
    (mark : Action (Call Root g os B) (Address Root g os B))
    (H : Chronology (actualPresentation Root g os B hinit) seen (old++[mark]))
    (hCanon : ∀ a∈g.toFinset,a.1<a.2) (hN : ∀ a∈g.toFinset,a.2<n)
    (hAll : within seen g.toFinset=seed) (hPos : 0<seed.card)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (offers : Finset Offer) (sparsity : ℕ) (hSparse : ∀ U,(within U seed).card≤sparsity*U.card)
    (hInitial : seen.card≤2*seed.card) (M : Finset Edge)
    (e : HostEdge g) (w : List (OfferType (trimOffers os ban))) (b : ℕ)
    (hb : 1<b) (hbW : b≤w.length)
    (hRead : OldPrivateReadWord seed ban e old (w.take b)) :
    let P := actualPresentation Root g os B hinit
    let hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
      fun f hf=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
    M⊆ordinaryPhysicalSnapshot P seed seen old →
    extraSnapshot P seed seen old=∅ →
    extraSnapshot P seed seen (old++[mark])≠∅ →
    (∀ (h : Chronology P seen old) (R : Finset Edge),
      let S : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
      ((h.birthLog P hHost hCanon S).asResourceForest.retain R).card≤R.card*(D+1)) →
    ∃ (z : Edge) (c : Call Root g os B) (o : Address Root g os B) (k : ℕ)
      (code : CappedShapeCode n seed.card k 0 1 ((2*sparsity+15)*1+(insert z M).card))
      (F : LabelledPlane PhysicalShapeNode) (marks X : Finset Edge),
      mark=Action.invoke c o ∧ (insert z M).card≤M.card+1 ∧
      z∈marks ∧ M⊆marks ∧ z∉seed ∧
      decodeCappedShape seed seen code=some (F,marks,X) ∧
      X.card=seed.card+1+2*(k+1) ∧ X⊆g.toFinset ∧
      decodedOldWord seed ban F.visibleBirthList.toFinset marks z=some (w.take (b-1)) := by
  classical
  intro P hHost hM hClean hDirty hDpt
  let hs : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
  let hCh : Chronology P seen old := H.prefix P
  obtain ⟨z,hz,hzNot,hZ⟩ := actual_old_frontier_read_selects_one_registered_endpoint hinit
    seed seen ban D hD Js hSeen hRoots old hOld hCh hCanon hAll hBan hClean e w b hb hbW hRead
  have hAdd : insert z M⊆ordinaryPhysicalSnapshot P seed seen old :=
    Finset.insert_subset_iff.mpr ⟨hz,hM⟩
  obtain ⟨c,o,k,code,F,marks,X,hMark,_,_,hCode,hMarks,hCard,hSub,⟨hCh',hRows⟩,_⟩ :=
    first_additional_extra_chart_exact_rejected_marker P hHost seed seen old mark H hCanon hN
      hAll hPos offers sparsity hSparse hInitial (insert z M) hAdd hClean hDirty D hDpt
  let L := hCh.birthLog P hHost hCanon hs
  have hOrd : z∈L.ordinary := by
    rw [←actual_ordinary_physical_snapshot_eq_birth_log P hHost seed seen old hCh hCanon hs]
    exact hz
  have hZmark : z∈marks := hMarks (Finset.mem_insert_self _ _)
  refine ⟨z,c,o,k,code,F,marks,X,hMark,Finset.card_insert_le _ _,hZmark,?_,hzNot,hCode,hCard,hSub,?_⟩
  · exact (Finset.subset_insert _ _).trans hMarks
  · change decodedOldWord L.seed ban F.visibleBirthList.toFinset marks z=_
    exact actual_ordinary_frontier_mark_decodes_from_rows L ban _ marks z (w.take (b-1))
      hRows.symm hZmark hOrd hZ

end
end JSP960.TrueFourCycle

module

public import TrueFourCycleNativeLateExteriorChartWord
public import TrueFourCycleNativeLateExactRejectedChartMarks
@[expose] public section

/-! The old frontier comes from the literal rejected physical
marker, not from a new postselection on unseen data. The
frontier consumes one optional existing endpoint mark. For a
zero- or one-letter old segment no additional endpoint is
needed. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B n : ℕ}

set_option maxHeartbeats 6000000 in
theorem actual_stopped_exterior_capture_exact_old_frontier_with_birthlog
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (D : ℕ) (hD : D≤B) (J : List (MixedJob (Address Root g os B) (Call Root g os B) ℝ))
    (hSeen : ∀ j∈J,coversFocus seen (physicalCall j.root).focus)
    (hRoots : ∀ j∈J,(physicalCall j.root).focus⊆seed ∧ j.root.history.back=[])
    (old : CatalogTape Root g os B)
    (hOld : old<+:mixedTrace (actualPresentation Root g os B hinit) D J)
    (mark : Action (Call Root g os B) (Address Root g os B))
    (H : Chronology (actualPresentation Root g os B hinit) seen (old++[mark]))
    (hCanon : ∀ t∈g.toFinset,t.1<t.2) (hN : ∀ t∈g.toFinset,t.2<n)
    (hAll : within seen g.toFinset=seed) (hPos : 0<seed.card)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (offers : Finset Offer) (a : ℕ) (hSparse : ∀ U,(within U seed).card≤a*U.card)
    (hInitial : seen.card≤2*seed.card)
    (e : HostEdge g) (w : List (OfferType (trimOffers os ban))) (d : ℕ) (hd : d≤w.length)
    (hRead : 0<d→OldPrivateReadWord seed ban e old (w.take d)) :
    let P := actualPresentation Root g os B hinit
    let hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
      fun f hf=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
    extraSnapshot P seed seen old=∅ →
    extraSnapshot P seed seen (old++[mark])≠∅ →
    (∀ (h : Chronology P seen old) (R : Finset Edge),
      let S : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
      ((h.birthLog P hHost hCanon S).asResourceForest.retain R).card≤R.card*(D+1)) →
    ∃ (z : Option Edge) (b : ℕ)
      (code : CappedShapeCode n seed.card b 0 1 (2*a+15+z.toList.length))
      (F : LabelledPlane PhysicalShapeNode) (marks X : Finset Edge),
      z.toList.toFinset⊆marks ∧ z.isSome=decide (1<d) ∧
      b≤(2*a+15+z.toList.length)*(D+1) ∧
      decodeCappedShape seed seen code=some (F,marks,X) ∧
      X.card=seed.card+1+2*(b+1) ∧ X⊆g.toFinset ∧
      decodedExteriorOldPrefix seed ban F.visibleBirthList.toFinset marks z=some (w.take (d-1)) ∧
      (∃ H₀ : Chronology P seen old,
        let hs : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
        let L := H₀.birthLog P hHost hCanon hs
        F.visibleBirthList.toFinset=retainedPhysicalBirthRows L marks ∧
          b=(L.retainedBirths marks).card ∧ marks⊆L.ordinary ∧
          marks.card≤2*a+15+z.toList.length ∧ L.extra=∅) ∧
      let U := lateDecodedSeen seen F
      let core := F.decodedScaffold seed ∅
      within U g.toFinset=core ∧ seed⊆core ∧
      Chronology P U old ∧ extraSnapshot P core U old=∅ := by
  classical
  intro P hHost hClean hDirty hDepth
  by_cases hb : 1<d
  · have hOldChron : Chronology P seen old := H.prefix P
    obtain ⟨z,hz,_hzNot,hW⟩ := actual_old_frontier_read_selects_one_registered_endpoint hinit
      seed seen ban D hD J hSeen hRoots old hOld hOldChron hCanon hAll hBan hClean e w d hb hd (hRead (by omega))
    have hM : ({z}:Finset Edge)⊆ordinaryPhysicalSnapshot P seed seen old :=
      Finset.singleton_subset_iff.mpr hz
    obtain ⟨c,o,b,code,F,marks,X,_,hB,_,hDec,hM',hCard,hSub,⟨H₀,hRows,hBirth,hMO,hMC,hZero⟩,hEnlarged⟩ :=
      first_additional_extra_chart_retains_exact_birthlog_metadata P hHost seed seen old mark H hCanon hN
        hAll hPos offers a hSparse hInitial {z} hM hClean hDirty D hDepth
    let hs : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
    let L := H₀.birthLog P hHost hCanon hs
    have hOrd : z∈L.ordinary := by
      rw [←actual_ordinary_physical_snapshot_eq_birth_log P hHost seed seen old H₀ hCanon hs]
      exact hz
    have hZm : z∈marks := hM' (Finset.mem_singleton_self _)
    have hCodeW : decodedOldWord (os:=os) seed ban F.visibleBirthList.toFinset marks z=some (w.take (d-1)) :=
      actual_ordinary_frontier_mark_decodes_from_rows L ban _ marks z _ hRows.symm hZm hOrd hW
    have hSize : (2*a+15)*1+({z}:Finset Edge).card=2*a+15+(some z).toList.length := by simp
    rw [hSize] at hB
    revert hDec code
    rw [hSize]
    intro code hDec
    exact ⟨some z,b,code,F,marks,X,by simpa using hM',by simp [hb],hB,hDec,hCard,hSub,hCodeW,⟨H₀,hRows,hBirth,hMO,by simpa using hMC,hZero⟩,hEnlarged⟩
  · obtain ⟨c,o,b,code,F,marks,X,_,hB,_,hDec,_,hCard,hSub,⟨H₀,hRows,hBirth,hMO,hMC,hZero'⟩,hEnlarged⟩ :=
      first_additional_extra_chart_retains_exact_birthlog_metadata P hHost seed seen old mark H hCanon hN
        hAll hPos offers a hSparse hInitial ∅ (Finset.empty_subset _) hClean hDirty D hDepth
    have hSize : (2*a+15)*1+(∅:Finset Edge).card=2*a+15+(none : Option Edge).toList.length := by simp
    rw [hSize] at hB
    revert hDec code
    rw [hSize]
    intro code hDec
    have hZero : d-1=0 := by omega
    exact ⟨none,b,code,F,marks,X,by simp,by simp [hb],hB,hDec,hCard,hSub,by
      simp [decodedExteriorOldPrefix,hZero],⟨H₀,hRows,hBirth,hMO,by simpa using hMC,hZero'⟩,hEnlarged⟩

end
end JSP960.TrueFourCycle

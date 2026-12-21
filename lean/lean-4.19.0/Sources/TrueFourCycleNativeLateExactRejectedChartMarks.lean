module

public import TrueFourCycleNativeLateExactRejectedChart
@[expose] public section

/-! Extract a capped chart at the *literal rejected marker* of the
shared six-phase read program. Positively paid paths may be attached
later, but this old part, its induced replay seed, and its finite
retention budget are fixed before any clocks from the extension. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O C : Type*} {g : Graph} {os : List Offer} {n : ℕ}



set_option maxHeartbeats 4100000 in
theorem first_additional_extra_chart_retains_exact_birthlog_metadata
    (P : Presentation O C g os) (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (seed : Finset Edge) (seen : Finset ℕ) (old : List (Action C O)) (mark : Action C O)
    (H : Chronology P seen (old++[mark]))
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hN : ∀ e∈g.toFinset,e.2<n)
    (hAll : within seen g.toFinset=seed) (hPos : 0<seed.card)
    (offers : Finset Offer) (sparsity : ℕ) (hSparse : ∀ U,(within U seed).card≤sparsity*U.card)
    (hInitial : seen.card≤2*seed.card) (M : Finset Edge)
    (hM : M⊆ordinaryPhysicalSnapshot P seed seen old)
    (hOldClean : extraSnapshot P seed seen old=∅)
    (hExtra : extraSnapshot P seed seen (old++[mark])≠∅) (D : ℕ)
    (hDepth : ∀ (h : Chronology P seen old) (R : Finset Edge),
      let S : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
      ((h.birthLog P hHost hCanon S).asResourceForest.retain R).card≤R.card*(D+1)) :
    ∃ (c : C) (o : O) (b : ℕ)
      (code : CappedShapeCode n seed.card b 0 1 ((2*sparsity+15)*1+M.card))
      (F : LabelledPlane PhysicalShapeNode) (marks X : Finset Edge),
      mark=Action.invoke c o ∧ b≤((2*sparsity+15)*1+M.card)*(D+1) ∧
      (visit P c o).third∉advance P seen old ∧
      decodeCappedShape seed seen code=some (F,marks,X) ∧
      M⊆marks ∧ X.card=seed.card+1+2*(b+1) ∧ X⊆g.toFinset ∧
      (∃ H₀ : Chronology P seen old,
        let hSeed : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
        let L := H₀.birthLog P hHost hCanon hSeed
        F.visibleBirthList.toFinset=retainedPhysicalBirthRows L marks ∧
          b=(L.retainedBirths marks).card ∧ marks⊆L.ordinary ∧ marks.card≤2*sparsity+15+M.card ∧ L.extra=∅) ∧
      let U := lateDecodedSeen seen F
      let core := F.decodedScaffold seed ∅
      within U g.toFinset=core ∧ seed⊆core ∧
      Chronology P U old ∧ extraSnapshot P core U old=∅ := by
  classical
  let hSeed : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
  let whole := old++[mark]
  let oldMarks := availablePhysicalCutMarks P seed seen M
  have hOrd p (h : Chronology P seen p) (_hp : p<+:whole) :
      oldMarks p⊆(h.birthLog P hHost hCanon hSeed).ordinary :=
    (available_physical_cut_marks_valid P hHost seed seen M p h hCanon hSeed).2
  have hEmpty : (extraSnapshot P seed seen []).card<1 := by
    simp [extraSnapshot,timelineVisits,advance,hAll,firstIntroductions,listedBirthEdges]
  obtain ⟨early,late,c,o,hEq,hThird,H₀,new,_,hJ,hK,F,code,X,hF,_,hDecoder,hCard,hSub⟩ :=
    chronological_capped_geometry_with_exact_active_crossing P hHost seed seen whole H hCanon hN
      hSeed hPos offers sparsity hSparse hInitial 1 oldMarks M.card
      (fun _=>Finset.card_le_card Finset.inter_subset_left) hOrd hEmpty
      (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hExtra))
  let L := H₀.birthLog P hHost hCanon hSeed
  let z := visit P c o
  let pivot := edge (z.pivot false) (z.pivot true)
  let marks := L.repairMarks offers ∪ L.cappedExtraMarks z.third new pivot ∪ oldMarks early
  have he : early<+:whole := ⟨_,hEq.symm⟩
  have hEarlyClean : extraSnapshot P seed seen early=∅ := by
    have h0 : L.extra.card=0 := by change L.extra.card<1 at hJ; omega
    exact (H₀.extraSnapshot_eq P hHost hCanon hSeed).trans (Finset.card_eq_zero.mp h0)
  have hOld : old<+:whole := ⟨[mark],rfl⟩
  have hOldE : old<+:early := by
    rcases List.prefix_or_prefix_of_prefix hOld he with h|h
    · exact h
    · by_cases hLen : early.length=old.length
      · rw [h.eq_of_length hLen]
      · have hMore : early.length<old.length := lt_of_le_of_ne h.length_le hLen
        have hPre : early++[Action.invoke c o]<+:whole := ⟨late,by
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using hEq.symm⟩
        have hOld' : early++[Action.invoke c o]<+:old := by
          rcases List.prefix_or_prefix_of_prefix hPre hOld with h'|h'
          · exact h'
          · have hLen' := h'.length_le
            simp only [List.length_append,List.length_singleton] at hLen'
            rw [h'.eq_of_length (by simp only [List.length_append,List.length_singleton]; omega)]
        obtain ⟨tail,hTail⟩ := hOld'
        have hC : Chronology P seen ((early++[Action.invoke c o])++tail) := by
          obtain ⟨rest,hRest⟩ := hOld
          have hRest' : old++rest=old++[mark] := hRest
          have hFull : Chronology P seen (old++rest) := by
            rw [hRest']
            exact H
          have hCh : Chronology P seen old := hFull.prefix P
          exact hTail.symm ▸ hCh
        have hInc := extraSnapshot_monotone_append P hHost hC hCanon hSeed
        have hS := Finset.card_le_card hInc
        rw [hTail,hOldClean,Finset.card_empty] at hS
        have hh : 1≤(extraSnapshot P seed seen (early++[Action.invoke c o])).card := by assumption
        omega
  have hEO : early=old := by
    symm
    apply hOldE.eq_of_length
    have hLen : old.length+1=early.length+(late.length+1) := by
      simpa only [whole,List.length_append,List.length_cons,List.length_nil,Nat.zero_add] using
        congrArg List.length hEq
    have hle := hOldE.length_le
    omega
  have hMark : mark=Action.invoke c o := by
    have hEq' : old++[mark]=old++Action.invoke c o::late := by
      simpa only [whole,hEO] using hEq
    exact (List.cons.inj (List.append_cancel_left hEq')).1
  have hRet : (L.retainedBirths marks).card≤((2*sparsity+15)*1+M.card)*(D+1) := by
    have hV : (L.asResourceForest.retain marks).card≤marks.card*(D+1) := by
      subst early
      exact hDepth H₀ marks
    exact ((retained_births_card_le_physical_ancestry L marks).trans hV).trans
      (Nat.mul_le_mul_right _ (show marks.card≤((2*sparsity+15)*1+M.card) from by assumption))
  have hh : oldMarks early=M := available_physical_cut_marks_retain_earlier_endpoints P seed seen M hOldE hM
  have hM' : M⊆marks := hh ▸ Finset.subset_union_right
  have hDecodeRows := L.visible_label_set marks F hF
  have hDecodeCore : (F.mapNodes L.visibleShapeNode).decodedScaffold seed ∅=
      L.scaffold (L.retainedBirths marks) ∅ := L.decodedScaffold_eq marks F ∅ hF
  have hQ := actual_clean_retained_ancestry_replay_in_enlarged_seed P hHost H₀ hCanon hSeed hEarlyClean marks
  have hQ' : within (lateDecodedSeen seen (F.mapNodes L.visibleShapeNode)) g.toFinset=
      (F.mapNodes L.visibleShapeNode).decodedScaffold seed ∅ ∧
      seed⊆(F.mapNodes L.visibleShapeNode).decodedScaffold seed ∅ ∧
      Chronology P (lateDecodedSeen seen (F.mapNodes L.visibleShapeNode)) early ∧
      extraSnapshot P ((F.mapNodes L.visibleShapeNode).decodedScaffold seed ∅)
        (lateDecodedSeen seen (F.mapNodes L.visibleShapeNode)) early=∅ := by
    rw [lateDecodedSeen,hDecodeRows,hDecodeCore]
    simpa only [preplantRetainedSeen,preplantRetainedPairs,BirthLog.scaffold,Finset.union_empty] using hQ
  have hj : L.extra.card=0 := by change L.extra.card<1 at hJ; omega
  have hu : new.card=1 := by change L.extra.card+new.card=1 at hK; omega
  change CappedShapeCode n seed.card (L.retainedBirths marks).card L.extra.card new.card
    ((2*sparsity+15)*1+M.card) at code
  revert hDecoder code
  rw [hj,hu]
  intro code hDecoder
  have hMarksOrd : marks⊆L.ordinary := Finset.union_subset
    (Finset.union_subset (L.repairMarks_ordinary offers) (L.cappedExtraMarks_ordinary _ _ _))
    (hOrd early H₀ he)
  have hMarked : marks.card≤2*sparsity+15+M.card := by
    have := (show marks.card≤((2*sparsity+15)*1+M.card) from by assumption)
    simpa only [mul_one] using this
  have hRows : ∃ H' : Chronology P seen early,
      let B := H'.birthLog P hHost hCanon hSeed
      (F.mapNodes L.visibleShapeNode).visibleBirthList.toFinset=retainedPhysicalBirthRows B marks ∧
        (L.retainedBirths marks).card=(B.retainedBirths marks).card ∧
        marks⊆B.ordinary ∧ marks.card≤2*sparsity+15+M.card ∧ B.extra=∅ :=
    ⟨H₀,decoded_chart_recovers_retained_physical_birth_rows L marks F hF,rfl,
      hMarksOrd,hMarked,Finset.card_eq_zero.mp hj⟩
  exact ⟨c,o,(L.retainedBirths marks).card,code,F.mapNodes L.visibleShapeNode,marks,X,
    hMark,hRet,hEO ▸ hThird,hDecoder,hM',hCard,hSub,hEO ▸ hRows,hEO ▸ hQ'⟩

end
end JSP960.TrueFourCycle

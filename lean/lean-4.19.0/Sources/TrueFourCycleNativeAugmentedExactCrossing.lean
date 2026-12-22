module

public import TrueFourCyclePreplantedActualStop
public import TrueFourCycleNativeEnlargedMarksEncoder
@[expose] public section

/-! Retain the two active endpoints on the actual pre-crossing
birth log, along with the original geometric-repair marks.
Their additional bounded count affects only the shape entropy;
the stopped spread still pays each physical resource once. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 2500000 in
theorem chronological_capped_geometry_with_exact_active_crossing
    {O Cx : Type*} {g : Graph} {os : List Offer} {n : ℕ}
    (P : Presentation O Cx g os)
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (seed : Finset Edge) (seen : Finset ℕ)
    (xs : List (Action Cx O)) (H : Chronology P seen xs)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hBound : ∀ e∈g.toFinset,e.2<n)
    (hSeed : seed⊆within seen g.toFinset) (hSeedPos : 0<seed.card)
    (offers : Finset Offer)
    (a : ℕ) (hSparse : ∀ U,(within U seed).card≤a*U.card)
    (hInitial : seen.card≤2*seed.card) (q : ℕ)
    (extraMarks : List (Action Cx O)→Finset Edge) (Kextra : ℕ)
    (hExtraCard : ∀ p,(extraMarks p).card≤Kextra)
    (hExtraOrdinary : ∀ p (h : Chronology P seen p),p<+:xs→
      extraMarks p⊆(h.birthLog P hHost hCanon hSeed).ordinary)
    (hStart : (extraSnapshot P seed seen []).card<q)
    (hFull : q≤(extraSnapshot P seed seen xs).card) :
    ∃ (early late : List (Action Cx O)) (c : Cx) (o : O),
      xs=early++Action.invoke c o::late ∧
      (visit P c o).third∉advance P seen early ∧
      ∃ H₀ : Chronology P seen early,
        let L := H₀.birthLog P hHost hCanon hSeed
        ∃ new : Finset Edge,
          q≤(extraSnapshot P seed seen (early++[Action.invoke c o])).card ∧
          L.extra.card<q ∧ L.extra.card+new.card=q ∧
          let z := visit P c o
          let p := edge (z.pivot false) (z.pivot true)
          let M := L.repairMarks offers ∪ L.cappedExtraMarks z.third new p ∪ extraMarks early
          ∃ (F : LabelledPlane (Edge⊕Fin (firstIntroductions seen (timelineVisits P early)).length))
            (code : CappedShapeCode n seed.card (L.retainedBirths M).card L.extra.card new.card ((2*a+15)*q+Kextra))
            (X : Finset Edge),
            (∀ x u,(x,u)∈F.entries none ↔
              x∈(L.bipartiteRetention M).nodes ∧ L.bipartiteParent x=u) ∧
            M.card≤(2*a+15)*q+Kextra ∧
            decodeCappedShape seed seen code=some (F.mapNodes L.visibleShapeNode,M,X) ∧
            X.card=seed.card+q+2*((L.retainedBirths M).card+1) ∧ X⊆g.toFinset := by
  classical

  obtain ⟨early,late,c,o,K,hEq,hz,hPrev,hBefore,hAfter,hK,hStar,_⟩ :=
    crossing_prefix_and_capped_edges P hHost H hCanon hSeed q hStart hFull
  have hC : Chronology P seen (early++Action.invoke c o::late) := hEq ▸ H
  have hStep : Chronology P seen (early++[Action.invoke c o]) := by
    apply Chronology.prefix (ys := late) P
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hC
  let H₀ := hStep.prefix P
  let L := H₀.birthLog P hHost hCanon hSeed
  have hEx : extraSnapshot P seed seen early = L.extra := H₀.extraSnapshot_eq P hHost hCanon hSeed
  let z := visit P c o
  let new := K \ L.extra
  have hOldMem : L.extra ⊆ K := hEx ▸ hBefore
  have hUnion : L.extra ∪ new = K := Finset.union_sdiff_of_subset hOldMem
  have hk : L.extra.card+new.card=q := by
    rw [show new.card = K.card-L.extra.card from Finset.card_sdiff_of_subset hOldMem, hK]
    have hh := Finset.card_le_card hOldMem
    omega
  have hJ : L.extra.card < q := hEx ▸ hPrev
  have hEnr : L.enrolled = advance P seen early := H₀.birthLog_enrolled P hHost hCanon hSeed
  let p := edge (z.pivot false) (z.pivot true)
  have hCall := hC.at_invoke P
  have hCat := (visit_spec P hCall.1).2
  have hPOrd : z.pivot false < z.pivot true :=
    hCanon _ (List.mem_toFinset.mpr (P.focusInHost _ _ hCat))
  have hp : p ∈ within L.enrolled L.host := by
    have hE := hCall.2 _ hCat
    rw [show p = (z.pivot false,z.pivot true) by exact edge_of_le hPOrd.le]
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (P.focusInHost _ _ hCat),
      hEnr.symm ▸ hE.1,hEnr.symm ▸ hE.2⟩
  have hNewStar (e : Edge) (he : e ∈ new) : e.1 = z.third ∨ e.2 = z.third :=
    hStar e (hEx.symm ▸ he)
  have hNewAt (e : Edge) (he : e ∈ new) : e ∈ within (insert z.third L.enrolled) L.host := by
    have hX := (Finset.mem_sdiff.mp (hAfter (Finset.mem_sdiff.mp he).1)).1
    change e ∈ within (advance P seen (early++[Action.invoke c o])) g.toFinset at hX
    change e ∈ within (insert z.third L.enrolled) g.toFinset
    simpa [advance_append,hEnr,z] using hX
  have hNewHost : new ⊆ L.host := fun e he => (Finset.mem_filter.mp (hNewAt e he)).1
  have hEnds (e : Edge) (he : e ∈ new) : otherAt z.third e ∈ L.enrolled := by
    obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp (hNewAt e he)
    have hNe := (fresh_extra_encoded_as_star (hCanon _ (hNewHost he)) (hNewStar e he)).2
    have hAt : otherAt z.third e ∈ insert z.third L.enrolled := by
      unfold otherAt
      split
      · exact h₂
      · exact h₁
    exact (Finset.mem_insert.mp hAt).resolve_left hNe
  have hLabels (i : Fin (firstIntroductions seen (timelineVisits P early)).length) : L.label i < n := by
    have hh := (Finset.mem_filter.mp (L.ordinaryWithin (L.bornEdge_ordinary i false))).1
    obtain h | h := le_total (L.label i) (L.parent i false)
    · have hn := hBound _ hh
      change (edge (L.label i) (L.parent i false)).2 < n at hn
      rw [edge_of_le h] at hn
      exact lt_of_le_of_lt h hn
    · have hn := hBound _ hh
      change (edge (L.label i) (L.parent i false)).2 < n at hn
      rw [edge_comm,edge_of_le h] at hn
      exact hn
  have hzBound : z.third < n := by
    have hH := hHost _ (P.sound c o hCall.1).1
    have hh : edge z.third (z.pivot false) ∈ g.toFinset := by
      apply hH
      rw [← (visit_spec P hCall.1).1]
      exact z.spoke_in_face false
    have HN := hBound _ hh
    rcases le_total z.third (z.pivot false) with h | h
    · rw [edge_of_le h] at HN
      exact lt_of_le_of_lt h HN
    · rw [edge_comm,edge_of_le h] at HN
      exact HN
  let C := (2*a+15)*q+Kextra
  have hOldMarks := L.repairMarks_card offers a hSparse
  have hCaps : (L.repairMarks offers).card+2*new.card+1 ≤ (2*a+15)*q := by
    have hx : (2*a+12)*L.extra.card ≤ (2*a+12)*q := Nat.mul_le_mul_left _ hJ.le
    have hy : new.card ≤ q := by omega
    nlinarith [Nat.mul_le_mul_left (2*a+12) hJ.le]
  let M := L.repairMarks offers ∪ L.cappedExtraMarks z.third new p ∪ extraMarks early
  have hPre : early<+:xs := ⟨_,hEq.symm⟩
  have hOrd : M⊆L.ordinary := Finset.union_subset
    (Finset.union_subset (L.repairMarks_ordinary offers) (L.cappedExtraMarks_ordinary _ _ _))
    (hExtraOrdinary early H₀ hPre)
  have hMin : (L.repairMarks offers ∪ L.cappedExtraMarks z.third new p).card≤(2*a+15)*q :=
    (Finset.card_union_le ..).trans
    ((Nat.add_le_add_left (L.cappedExtraMarks_card z.third new p) _).trans (by simpa [Nat.add_assoc] using hCaps))
  have hMC : M.card≤C := (Finset.card_union_le ..).trans (Nat.add_le_add hMin (hExtraCard early))
  obtain ⟨F,code,hF,hCode⟩ := L.actual_capped_shape_code_of_enlarged_marks offers z new p rfl hp hPOrd.le
    hNewStar hNewHost hEnds M C hOrd hMC Finset.subset_union_left hLabels hzBound hInitial (by
      change 0 < seed.card+L.extra.card
      omega)
  let G := F.mapNodes L.visibleShapeNode
  let E := L.scaffold (L.retainedBirths M) K ∪ crossingSpokes z
  have hBounds := crossing_exact_scaffold P hHost hStep hCanon hSeed hz K hAfter (L.retainedBirths M)

  have hNow : q≤(extraSnapshot P seed seen (early++[Action.invoke c o])).card :=
    hK.symm ▸ Finset.card_le_card hAfter
  refine ⟨early,late,c,o,hEq,hz,H₀,new,hNow,hJ,hk,F,code,E,hF,hMC,?_,?_,hBounds.1⟩
  · rw [hUnion] at hCode
    exact hCode
  · change E.card = seed.card + q + 2 * ((L.retainedBirths M).card + 1)
    rw [← hK]
    exact hBounds.2

end
end JSP960.TrueFourCycle




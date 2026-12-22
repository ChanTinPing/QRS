module

public import BookJointSurvivalCappedCode
public import TrueFourCycleNativeSelectorDecodedSupport
@[expose] public section

/-! In addition to the geometric defect, a paid witness retains a
fixed number of ordinary marked endpoints (for the active probes).
These are part of the same decoded support; they are not a second
set of labels paid after conditioning on the defect. -/
namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess Timeline
noncomputable section

theorem retained_births_monotone_by_marks {m : ℕ} (L : BirthLog m)
    {M N : Finset Edge} (h : M⊆N) : L.retainedBirths M⊆L.retainedBirths N := by
  classical
  intro i hi
  obtain ⟨b,hb⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨he,f,hf,hR⟩ := Finset.mem_filter.mp hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,Finset.mem_filter.mpr ⟨he,f,h hf,hR⟩⟩

theorem scaffold_monotone_by_births {m : ℕ} (L : BirthLog m)
    (extra : Finset Edge) {S T : Finset (Fin m)} (h : S⊆T) :
    L.scaffold S extra⊆L.scaffold T extra := by
  classical
  have hCh : L.selectedBirthResources S⊆L.selectedBirthResources T := by
    unfold BirthLog.selectedBirthResources
    exact Finset.image_subset_image (Finset.product_subset_product h Finset.Subset.rfl)
  exact Finset.union_subset_union (Finset.union_subset_union Finset.Subset.rfl hCh) Finset.Subset.rfl

set_option maxHeartbeats 1250000 in
theorem BirthLog.actual_capped_shape_code_of_enlarged_marks {m n : ℕ} (L : BirthLog m)
    (offers : Finset Offer) (z : PivotVisit) (new : Finset Edge)
    (p : Edge) (hPivot : p = edge (z.pivot false) (z.pivot true))
    (hp : p ∈ within L.enrolled L.host)
    (hVOrd : z.pivot false ≤ z.pivot true)
    (hStar : ∀ e ∈ new, e.1 = z.third ∨ e.2 = z.third)
    (hNewHost : new ⊆ L.host)
    (hEndpoints : ∀ e ∈ new, otherAt z.third e ∈ L.enrolled)
    (M : Finset Edge) (C : ℕ)
    (hMord : M⊆L.ordinary) (hMC : M.card≤C)
    (hIncl : L.repairMarks offers ∪ L.cappedExtraMarks z.third new p⊆M)
    (hLabel : ∀ i, L.label i < n) (hz : z.third < n)
    (hInitial : L.initial.card ≤ 2*L.seed.card)
    (hRootPos : 0 < L.seed.card+L.extra.card) :
    let r := L.seed.card
    let b := (L.retainedBirths M).card
    let j := L.extra.card
    ∃ (F : LabelledPlane (Edge ⊕ Fin m)) (code : CappedShapeCode n r b j new.card C),
      (∀ x q, (x,q) ∈ F.entries none ↔ x ∈ (L.bipartiteRetention M).nodes ∧
        L.bipartiteParent x = q) ∧
      decodeCappedShape L.seed L.initial code =
        some (F.mapNodes L.visibleShapeNode,M,
          L.scaffold (L.retainedBirths M) (L.extra ∪ new) ∪ crossingSpokes z) := by
  classical
  intro r b j
  obtain ⟨F,old,hF,hOld⟩ := L.actual_parameterized_shape offers M C hMord hMC
    (Finset.subset_union_left.trans hIncl) hLabel hInitial hRootPos
  have hMono := retained_births_monotone_by_marks L hIncl
  let S := L.scaffold (L.retainedBirths M) L.extra
  let V := L.initial ∪ (L.retainedBirths M).image L.label
  have hScap : S.card ≤ r+2*b+j := by
    have hh := L.scaffold_exact_card (L.retainedBirths M) (Finset.Subset.rfl (s := L.extra))
    change S.card = r+j+2*b at hh
    omega
  have hVcap : V.card ≤ 2*r+b :=
    (Finset.card_union_le ..).trans (Nat.add_le_add hInitial Finset.card_image_le)
  let pivotRef := dictionaryRef S hScap ⟨p,(scaffold_monotone_by_births L L.extra hMono) (L.capped_pivot_on_scaffold offers z.third new p hp)⟩
  have hpread : dictionaryRead S (0,0) pivotRef = p := dictionary_roundtrip S hScap (0,0) _
  let Y := new.equivFin
  let refs (i : Fin new.card) := dictionaryRef V hVcap ⟨otherAt z.third (Y.symm i).val,
    (Finset.union_subset_union Finset.Subset.rfl (Finset.image_subset_image hMono))
      (L.capped_old_endpoints_in_dictionary offers z.third new p hEndpoints _ (Y.symm i).property)⟩
  have hPos (i : Fin new.card) : edge z.third (dictionaryRead V 0 (refs i)) = (Y.symm i).val := by
    rw [show dictionaryRead V 0 (refs i) = otherAt z.third (Y.symm i).val from dictionary_roundtrip V hVcap 0 _]
    exact (fresh_extra_encoded_as_star (L.hostCanonical _
      (hNewHost (Y.symm i).property)) (hStar _ (Y.symm i).property)).1
  have hImage : (Finset.univ : Finset (Fin new.card)).image
      (fun i => edge z.third (dictionaryRead V 0 (refs i))) = new := by
    ext e
    simp only [Finset.mem_image,Finset.mem_univ,true_and,hPos]
    constructor
    · rintro ⟨i,rfl⟩
      exact (Y.symm i).property
    · intro he
      exact ⟨Y ⟨e,he⟩,by simp⟩
  have hSpoke : ({edge z.third p.1,edge z.third p.2} : Finset Edge) = crossingSpokes z := by
    rw [hPivot,edge_of_le hVOrd]
    rfl
  refine ⟨F,⟨old,⟨z.third,hz⟩,pivotRef,refs⟩,hF,?_⟩
  change (decodeParameterizedShape L.seed L.initial old >>= _) = _
  rw [hOld]
  change some (F.mapNodes L.visibleShapeNode,M,
    (F.mapNodes L.visibleShapeNode).decodedScaffold L.seed L.extra ∪
      (Finset.univ : Finset (Fin new.card)).image
        (fun i => edge z.third (dictionaryRead (L.initial ∪
          ((F.mapNodes L.visibleShapeNode).visibleBirthList.map Prod.fst).toFinset) 0 (refs i))) ∪
      {(edge z.third (dictionaryRead ((F.mapNodes L.visibleShapeNode).decodedScaffold L.seed L.extra)
        (0,0) pivotRef).1), (edge z.third
          (dictionaryRead ((F.mapNodes L.visibleShapeNode).decodedScaffold L.seed L.extra)
            (0,0) pivotRef).2)}) = _
  rw [L.visible_label_set M F hF,L.decodedScaffold_eq M F L.extra hF]
  change some (F.mapNodes L.visibleShapeNode,M,S ∪
    (Finset.univ : Finset (Fin new.card)).image
      (fun i => edge z.third (dictionaryRead V 0 (refs i))) ∪ _) = _
  rw [hImage,hpread,hSpoke]
  simp only [S,BirthLog.scaffold,Finset.union_assoc]

end
end JSP960.BookJointSurvival


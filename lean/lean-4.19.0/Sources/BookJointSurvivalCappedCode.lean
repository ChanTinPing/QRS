module

public import BookJointSurvivalParameterizedShape
@[expose] public section

/-! A capped certificate extends the pre-crossing plane code by one
vertex label, one pivot reference, and one old endpoint per selected
new extra. Its decoded edge support is independent of the host/tape. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess Timeline

abbrev CappedShapeCode (n r b oldCount newCount markBudget : ℕ) :=
  ParameterizedShapeCode n r b oldCount markBudget × Fin n ×
    Fin (r+2*b+oldCount) × (Fin newCount → Fin (2*r+b))

noncomputable def decodeCappedShape {n r b j k C : ℕ}
    (seed : Finset Edge) (initial : Finset ℕ) (code : CappedShapeCode n r b j k C) :
    Option (LabelledPlane PhysicalShapeNode × Finset Edge × Finset Edge) := do
  let (old,z,pivotRef,refs) := code
  let (F,X,M) ← decodeParameterizedShape seed initial old
  let support := F.decodedScaffold seed X
  let labels := initial ∪ (F.visibleBirthList.map Prod.fst).toFinset
  let extras := (Finset.univ : Finset (Fin k)).image
    (fun i => edge z.val (dictionaryRead labels 0 (refs i)))
  let pivot := dictionaryRead support (0,0) pivotRef
  let spokes : Finset Edge := {edge z.val pivot.1,edge z.val pivot.2}
  pure (F,M,support ∪ extras ∪ spokes)

theorem BirthLog.visible_label_set {m : ℕ} (L : BirthLog m)
    (M : Finset Edge) (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p) :
    ((F.mapNodes L.visibleShapeNode).visibleBirthList.map Prod.fst).toFinset =
      (L.retainedBirths M).image L.label := by
  classical
  ext v
  simp only [List.mem_toFinset,List.mem_map,L.visibleBirthList_mem M F hT,Finset.mem_image]
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,he⟩
    exact ⟨i,hi,he⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨(L.label i,L.pivot i),⟨i,hi,rfl⟩,rfl⟩

theorem capped_shape_code_card (n r b j k C : ℕ) :
    Fintype.card (CappedShapeCode n r b j k C) =
      27^(3*b+C) * n^(b+1) * (r+j+1)^C * (2*r+b)^(2*j+k) *
        (r+2*b+j+1)^C * (r+2*b+j) := by
  change Fintype.card (ParameterizedShapeCode n r b j C ×
    (Fin n × Fin (r+2*b+j) × (Fin k → Fin (2*r+b)))) = _
  rw [Fintype.card_prod,parameterized_shape_code_card,
    Fintype.card_prod,Fintype.card_prod,Fintype.card_fun]
  simp only [Fintype.card_fin,pow_succ,pow_add]
  ring

set_option maxHeartbeats 1250000 in
theorem BirthLog.actual_capped_shape_code {m n : ℕ} (L : BirthLog m)
    (offers : Finset Offer) (z : PivotVisit) (new : Finset Edge)
    (p : Edge) (hPivot : p = edge (z.pivot false) (z.pivot true))
    (hp : p ∈ within L.enrolled L.host)
    (hVOrd : z.pivot false ≤ z.pivot true)
    (hStar : ∀ e ∈ new, e.1 = z.third ∨ e.2 = z.third)
    (hNewHost : new ⊆ L.host)
    (hEndpoints : ∀ e ∈ new, otherAt z.third e ∈ L.enrolled)
    (C : ℕ) (hCard : (L.repairMarks offers).card+2*new.card+1 ≤ C)
    (hLabel : ∀ i, L.label i < n) (hz : z.third < n)
    (hInitial : L.initial.card ≤ 2*L.seed.card)
    (hRootPos : 0 < L.seed.card+L.extra.card) :
    let M := L.repairMarks offers ∪ L.cappedExtraMarks z.third new p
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
  intro M r b j
  have hMord : M ⊆ L.ordinary := Finset.union_subset (L.repairMarks_ordinary offers)
    (L.cappedExtraMarks_ordinary z.third new p)
  have hMC : M.card ≤ C := by
    exact (Finset.card_union_le ..).trans ((Nat.add_le_add_left (L.cappedExtraMarks_card z.third new p)
      _).trans (by simpa [Nat.add_assoc] using hCard))
  obtain ⟨F,old,hF,hOld⟩ := L.actual_parameterized_shape offers M C hMord hMC
    Finset.subset_union_left hLabel hInitial hRootPos
  let S := L.scaffold (L.retainedBirths M) L.extra
  let V := L.initial ∪ (L.retainedBirths M).image L.label
  have hScap : S.card ≤ r+2*b+j := by
    have hh := L.scaffold_exact_card (L.retainedBirths M) (Finset.Subset.rfl (s := L.extra))
    change S.card = r+j+2*b at hh
    omega
  have hVcap : V.card ≤ 2*r+b :=
    (Finset.card_union_le ..).trans (Nat.add_le_add hInitial Finset.card_image_le)
  let pivotRef := dictionaryRef S hScap ⟨p,L.capped_pivot_on_scaffold offers z.third new p hp⟩
  have hpread : dictionaryRead S (0,0) pivotRef = p := dictionary_roundtrip S hScap (0,0) _
  let Y := new.equivFin
  let refs (i : Fin new.card) := dictionaryRef V hVcap ⟨otherAt z.third (Y.symm i).val,
    L.capped_old_endpoints_in_dictionary offers z.third new p hEndpoints _ (Y.symm i).property⟩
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
      {(edge z.third ((dictionaryRead ((F.mapNodes L.visibleShapeNode).decodedScaffold L.seed L.extra)
        (0,0) pivotRef).1)), (edge z.third
          ((dictionaryRead ((F.mapNodes L.visibleShapeNode).decodedScaffold L.seed L.extra)
            (0,0) pivotRef).2))}) = _
  rw [L.visible_label_set M F hF,L.decodedScaffold_eq M F L.extra hF]
  change some (F.mapNodes L.visibleShapeNode,M,S ∪
    (Finset.univ : Finset (Fin new.card)).image
      (fun i => edge z.third (dictionaryRead V 0 (refs i))) ∪ _) = _
  rw [hImage,hpread,hSpoke]
  simp only [S,BirthLog.scaffold,Finset.union_assoc]

end JSP960.BookJointSurvival

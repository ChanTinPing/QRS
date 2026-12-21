module

public import BookJointSurvivalStaticSlots
@[expose] public section

/-! A numeric witness determines a finite family of transparent assay
requests. Their controls are disjoint, including two requests with
partly overlapping base seed vertices. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess

abbrev ShapeAssayRequest := Edge ⊕ ((ℕ × Edge) × (ℕ × Edge))

noncomputable def LabelledPlane.shapeRequests (F : LabelledPlane PhysicalShapeNode)
    (seed marks : Finset Edge) : Finset ShapeAssayRequest := by
  classical
  exact ((seed \ F.visibleResourceSet).map ⟨Sum.inl,Sum.inl_injective⟩) ∪
    (((F.visibleBirthList.toFinset ×ˢ F.visibleBirthList.toFinset).filter
      (fun p => F.visiblePairCut marks p.1 p.2)).map ⟨Sum.inr,Sum.inr_injective⟩)

def shapeRequestFocus : ShapeAssayRequest → Finset Edge
  | .inl e => {e}
  | .inr p => {physicalBirthSpoke p.1 false,physicalBirthSpoke p.1 true}

theorem BirthLog.paid_source_has_unique_child {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    {i i' j : Fin m} {b b' d d' : Bool}
    (h : (L.asResourceForest.chainForest M).step (L.bornEdge j d) (L.bornEdge i b))
    (h' : (L.asResourceForest.chainForest M).step (L.bornEdge j d') (L.bornEdge i' b'))
    (hTwin : j ∉ L.retainedTwins M) : i = i' := by
  classical
  let T := L.asResourceForest
  let S := T.chainForest M
  have hB := ((T.mem_chainNodes_iff M _).mp h.1).1
  have hB' := ((T.mem_chainNodes_iff M _).mp h'.1).1
  have hEq : d = d' := by
    by_contra hn
    have hOpp : d' = !d := by cases d <;> cases d' <;> simp at hn ⊢
    have hNo := L.other_spoke_not_retained M hB hTwin
    exact hNo (hOpp ▸ hB')
  subst d'
  have hF : L.bornEdge i b ∈ children S.nodes S.parent (L.bornEdge j d) :=
    by simpa [children] using And.intro h.2.1 h.2.2
  have hF' : L.bornEdge i' b' ∈ children S.nodes S.parent (L.bornEdge j d) :=
    by simpa [children] using And.intro h'.2.1 h'.2.2
  have hc := T.chain_degree_at_most_one M h.1
  have he := Finset.card_le_one.mp hc _ hF _ hF'
  have hh : (i,b) = (i',b') := L.birth_code_injective he
  exact congrArg Prod.fst hh

theorem BirthLog.pair_request_actual {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true)
    (src dst : ℕ × Edge)
    (h : (F.mapNodes L.visibleShapeNode).visiblePairCut M src dst) :
    ∃ (i j : Fin m) (b d : Bool),
      src = (L.label j,L.pivot j) ∧ dst = (L.label i,L.pivot i) ∧
      j ∉ L.retainedTwins M ∧
      (L.asResourceForest.chainForest M).step (L.bornEdge j d) (L.bornEdge i b) := by
  obtain ⟨j,_,rfl⟩ := (L.visibleBirthList_mem M F hT src).mp h.1
  obtain ⟨i,_,rfl⟩ := (L.visibleBirthList_mem M F hT dst).mp h.2.1
  obtain ⟨hTn,b,d,hLink⟩ := (L.decoded_pair_cut_iff M F hT hOrient i j).mp h
  exact ⟨i,j,b,d,rfl,rfl,hTn,hLink⟩

theorem BirthLog.request_foci_disjoint {m : ℕ} (L : BirthLog m) (M : Finset Edge)
    (F : LabelledPlane (Edge ⊕ Fin m))
    (hT : ∀ x p, (x,p) ∈ F.entries none ↔
      x ∈ (L.bipartiteRetention M).nodes ∧ L.bipartiteParent x = p)
    (hOrient : ∀ i, L.parent i false ≤ L.parent i true) :
    ∀ x y, x ∈ (F.mapNodes L.visibleShapeNode).shapeRequests L.seed M →
      y ∈ (F.mapNodes L.visibleShapeNode).shapeRequests L.seed M → x ≠ y → Disjoint (shapeRequestFocus x) (shapeRequestFocus y) := by
  classical
  have hs (e : Edge) : (Sum.inl e : ShapeAssayRequest) ∈
      (F.mapNodes L.visibleShapeNode).shapeRequests L.seed M → e ∈ L.seed := by
    simp [LabelledPlane.shapeRequests]
    exact fun h _ => h
  have hp (p : (ℕ × Edge) × (ℕ × Edge)) :
      (Sum.inr p : ShapeAssayRequest) ∈ (F.mapNodes L.visibleShapeNode).shapeRequests L.seed M →
        (F.mapNodes L.visibleShapeNode).visiblePairCut M p.1 p.2 := by
    simp [LabelledPlane.shapeRequests]
  have hF (i j : Fin m) : shapeRequestFocus (.inr ((L.label j,L.pivot j),(L.label i,L.pivot i))) =
      {L.bornEdge j false,L.bornEdge j true} := by
    simp [shapeRequestFocus,L.canonical_spoke_recovery j false (hOrient j),
      L.canonical_spoke_recovery j true (hOrient j)]
  have cross (e : Edge) (he : e ∈ L.seed) (i j : Fin m) :
      Disjoint (shapeRequestFocus (.inl e))
        (shapeRequestFocus (.inr ((L.label j,L.pivot j),(L.label i,L.pivot i)))) := by
    rw [hF]
    apply Finset.disjoint_left.mpr
    intro v hv hV
    have hVE : v = e := Finset.mem_singleton.mp hv
    subst v
    simp only [Finset.mem_insert,Finset.mem_singleton] at hV
    rcases hV with rfl | rfl
    · exact L.bornEdge_not_seed j false he
    · exact L.bornEdge_not_seed j true he
  intro x y hx hy hne
  cases x with
  | inl e =>
    cases y with
    | inl f =>
      exact Finset.disjoint_singleton.mpr (fun he => hne (congrArg Sum.inl he))
    | inr p =>
      obtain ⟨i,j,b,d,hs',hd',_,_⟩ := L.pair_request_actual M F hT hOrient p.1 p.2 (hp p hy)
      rcases p with ⟨s,t⟩
      change s = _ at hs'
      change t = _ at hd'
      subst s
      subst t
      exact cross e (hs e hx) i j
  | inr p =>
    obtain ⟨i,j,b,d,hs',hd',hTn,hL⟩ := L.pair_request_actual M F hT hOrient p.1 p.2 (hp p hx)
    rcases p with ⟨s,t⟩
    change s = _ at hs'
    change t = _ at hd'
    subst s
    subst t
    cases y with
    | inl e => exact (cross e (hs e hy) i j).symm
    | inr q =>
      obtain ⟨i',j',b',d',hSq,hDq,_,hL'⟩ := L.pair_request_actual M F hT hOrient q.1 q.2 (hp q hy)
      rcases q with ⟨s,t⟩
      change s = _ at hSq
      change t = _ at hDq
      subst s
      subst t
      rw [hF,hF]
      apply Finset.disjoint_left.mpr
      intro e he he'
      have getRole : ∀ i : Fin m, e ∈ ({L.bornEdge i false,L.bornEdge i true} : Finset Edge) →
          ∃ u, L.bornEdge i u = e := by
        intro l hl
        simp only [Finset.mem_insert,Finset.mem_singleton] at hl
        rcases hl with hh | hh
        · exact ⟨false,hh.symm⟩
        · exact ⟨true,hh.symm⟩
      obtain ⟨u,hu⟩ := getRole j he
      obtain ⟨u',hu'⟩ := getRole j' he'
      have hPair : (j,u) = (j',u') := L.birth_code_injective (hu.trans hu'.symm)
      have hj := congrArg Prod.fst hPair
      change j = j' at hj
      subst j'
      have hi := L.paid_source_has_unique_child M hL hL' hTn
      exact hne (hi ▸ rfl)

end JSP960.BookJointSurvival

module

public import TrueFourCycleEffectiveMixedNativeSpokeFaceJoint
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Set Finset JSP960.BookPrivateCavity JSP960.TerminalInvariants
open JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

def EffectiveOccupiedTriangleLabels (g : Graph) :=
  Σ u : GraphVertex g, {xy : ℕ×ℕ // xy.1≠xy.2 ∧
    edge u.1 xy.1∈g.toFinset ∧ edge u.1 xy.2∈g.toFinset ∧
    edge xy.1 xy.2∈g.toFinset}

def EffectiveOccupiedLinkCells (g : Graph) :=
  Σ u : GraphVertex g, {xy : effectivePhysicalSpoke g u×effectivePhysicalSpoke g u //
    offEndpoint u.1 xy.1.1.1 ≠ offEndpoint u.1 xy.2.1.1 ∧
    edge (offEndpoint u.1 xy.1.1.1) (offEndpoint u.1 xy.2.1.1)∈g.toFinset}

instance (g : Graph) : Fintype (EffectiveOccupiedLinkCells g) := by
  unfold EffectiveOccupiedLinkCells
  infer_instance

theorem effective_endpointOf_canonical_leg (u x : ℕ) : endpointOf (edge u x) u := by
  obtain h|h := le_total u x
  · rw [edge_of_le h]
    exact Or.inl rfl
  · rw [edge_comm u x,edge_of_le h]
    exact Or.inr rfl

theorem effective_offEndpoint_of_canonical_leg (u x : ℕ) (h : u≠x) :
    offEndpoint u (edge u x)=x := by
  obtain hle|hle := le_total u x
  · rw [edge_of_le hle]
    simp [offEndpoint]
  · rw [edge_comm u x,edge_of_le hle]
    simp [offEndpoint,Ne.symm h]

def effectiveOccupiedLabelsToCell (g : Graph)
    (hs : ∀ e∈g.toFinset,e.1<e.2) :
    EffectiveOccupiedTriangleLabels g→EffectiveOccupiedLinkCells g := fun ⟨u,xy,h⟩ =>
  let x : effectivePhysicalSpoke g u := ⟨⟨edge u.1 xy.1,h.2.1⟩,effective_endpointOf_canonical_leg _ _⟩
  let y : effectivePhysicalSpoke g u := ⟨⟨edge u.1 xy.2,h.2.2.1⟩,effective_endpointOf_canonical_leg _ _⟩
  ⟨u,⟨(x,y),by
    have hx : u.1≠xy.1 := by
      intro he
      have h' := hs _ h.2.1
      rw [he,edge_of_le le_rfl] at h'
      exact (lt_irrefl _) h'
    have hy : u.1≠xy.2 := by
      intro he
      have h' := hs _ h.2.2.1
      rw [he,edge_of_le le_rfl] at h'
      exact (lt_irrefl _) h'
    change offEndpoint u.1 (edge u.1 xy.1)≠offEndpoint u.1 (edge u.1 xy.2) ∧ _
    dsimp only [x,y]
    rw [effective_offEndpoint_of_canonical_leg _ _ hx,effective_offEndpoint_of_canonical_leg _ _ hy]
    exact ⟨h.1,h.2.2.2⟩⟩⟩

def effectiveOccupiedCellToLabels (g : Graph) (hs : ∀ e∈g.toFinset,e.1<e.2) :
    EffectiveOccupiedLinkCells g→EffectiveOccupiedTriangleLabels g := fun ⟨u,xy,h⟩ =>
  ⟨u,⟨(offEndpoint u.1 xy.1.1.1,offEndpoint u.1 xy.2.1.1),⟨h.1,
    (star_edge_offEndpoint _ _ (hs _ xy.1.1.2) xy.1.2).1.symm ▸ xy.1.1.2,
    (star_edge_offEndpoint _ _ (hs _ xy.2.1.2) xy.2.2).1.symm ▸ xy.2.1.2,h.2⟩⟩⟩

set_option maxHeartbeats 900000 in
def effectiveOccupiedLabelCellEquiv (g : Graph) (hs : ∀ e∈g.toFinset,e.1<e.2) :
    EffectiveOccupiedTriangleLabels g≃EffectiveOccupiedLinkCells g where
  toFun := effectiveOccupiedLabelsToCell g hs
  invFun := effectiveOccupiedCellToLabels g hs
  left_inv := by
    rintro ⟨u,⟨x,y⟩,h⟩
    dsimp only [effectiveOccupiedCellToLabels,effectiveOccupiedLabelsToCell]
    apply Sigma.ext (show u=u from rfl)
    apply heq_of_eq
    apply Subtype.ext
    apply Prod.ext
    · change offEndpoint u.1 (edge u.1 x)=x
      apply effective_offEndpoint_of_canonical_leg
      intro he
      have he' := hs (edge u.1 x) h.2.1
      rw [he,edge_of_le le_rfl] at he'
      exact (lt_irrefl _) he'
    · change offEndpoint u.1 (edge u.1 y)=y
      apply effective_offEndpoint_of_canonical_leg
      intro he
      have he' := hs (edge u.1 y) h.2.2.1
      rw [he,edge_of_le le_rfl] at he'
      exact (lt_irrefl _) he'
  right_inv := by
    rintro ⟨u,⟨x,y⟩,h⟩
    dsimp only [effectiveOccupiedCellToLabels,effectiveOccupiedLabelsToCell]
    apply Sigma.ext (show u=u from rfl)
    apply heq_of_eq
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      exact (star_edge_offEndpoint _ _ (hs _ x.1.2) x.2).1
    · apply Subtype.ext
      apply Subtype.ext
      exact (star_edge_offEndpoint _ _ (hs _ y.1.2) y.2).1

#print axioms effectiveOccupiedLabelCellEquiv
end
end JSP960.TrueFourCycle


module

public import TrueFourCycleHigherOffPhysicalPalette
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped Classical
noncomputable section

theorem higher_off_exceptional_ordinary_u_home {m : ℕ} (L : BirthLog m)
    (i j : Fin m) (z : ℕ)
    (hIJ : L.rank (L.label j)≤L.rank (L.label i))
    (hz : L.rank z≤L.rank (L.label i))
    (hE : L.extra={edge (L.label j) (L.label i)})
    (hO : edge (L.label j) z∈L.ordinary) :
    higherOffBirthAnchor L (edge (L.label j) z)=
      higherOffBirthAnchor L (pivotResource L j) := by
  apply higher_off_anchor_before_extra_has_home L (L.label j) (L.label i) hIJ hE
    j _ hO
  · rw [L.resourceRank_edge,max_le_iff]
    exact ⟨hIJ,hz⟩
  · exact (higher_off_incident_edge_iff ..).mpr (Or.inl rfl)

theorem higher_off_initial_pair_ordinary_is_seed {m : ℕ} (L : BirthLog m)
    (u z : ℕ) (hu : u∈L.initial) (hz : z∈L.initial)
    (hO : edge u z∈L.ordinary) :
    edge u z∈L.seed ∧ higherOffBirthAnchor L (edge u z)=edge u z := by
  have hSeed : edge u z∈L.seed := by
    rcases L.asEnrollment.ordinaryShape u z hO with h|h|h
    · exact h
    · have hlt := h.1
      change L.rank u<L.rank z at hlt
      simp [L.initRank _ hu,L.initRank _ hz] at hlt
    · have hlt := h.1
      change L.rank z<L.rank u at hlt
      simp [L.initRank _ hu,L.initRank _ hz] at hlt
  exact ⟨hSeed,higher_off_anchor_seed L hSeed⟩

/-- In the outside-root case, an exceptional u-side colour either
matches the v-side, or is exactly the seed edge joining u to the
earlier corner z. This is the input to the four-corner finite block. -/
theorem higher_off_exceptional_root_u_side {m : ℕ} (L : BirthLog m)
    (u v z : ℕ) (hu : u∈L.initial) (hUV : L.rank u≤L.rank v)
    (hz : L.rank z≤L.rank v)
    (hE : L.extra={edge u v})
    (huO : edge u z∈L.ordinary) (hvO : edge v z∈L.ordinary) :
    higherOffBirthAnchor L (edge u z)=higherOffBirthAnchor L (edge v z) ∨
      (z∈L.initial ∧ higherOffBirthAnchor L (edge u z)=edge u z) := by
  by_cases hSame : higherOffBirthAnchor L (edge u z)=higherOffBirthAnchor L (edge v z)
  · exact Or.inl hSame
  · have hZ := higher_off_distinct_corner_anchors_force_seed_corner L u v z hUV hz hE
      huO hvO hSame
    exact Or.inr ⟨hZ,(higher_off_initial_pair_ordinary_is_seed L u z hu hZ huO).2⟩

#print axioms higher_off_exceptional_root_u_side
end
end JSP960.TrueFourCycle

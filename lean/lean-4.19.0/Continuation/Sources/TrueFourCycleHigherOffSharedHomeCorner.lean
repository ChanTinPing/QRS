module

public import TrueFourCycleHigherOffExtraLaterBirth
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open scoped Classical
noncomputable section

/-- In the actual pre-v scaffold, an earlier nonroot z cannot join
different anchors through its two incident resources. Consequently,
any two distinct colors appearing at the older corner of this
sole-extra face are joined at an initial seed root. -/
theorem higher_off_distinct_corner_anchors_force_seed_corner {m : ℕ} (L : BirthLog m)
    (u v z : ℕ) (hu : L.rank u≤L.rank v) (hz : L.rank z≤L.rank v)
    (hExtra : L.extra={edge u v})
    (huO : edge u z∈L.ordinary) (hvO : edge v z∈L.ordinary)
    (hColour : higherOffBirthAnchor L (edge u z) ≠ higherOffBirthAnchor L (edge v z)) :
    z∈L.initial := by
  by_contra hInit
  have hZ : z∈L.enrolled := by
    have hP := (Finset.mem_filter.mp (L.ordinaryWithin hvO)).2
    rcases le_total v z with h|h
    · rw [edge_of_le h] at hP
      exact hP.2
    · rw [edge_comm v z,edge_of_le h] at hP
      exact hP.1
  have hBirth := (Finset.mem_union.mp hZ).resolve_left hInit
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hBirth
  have hU : L.resourceRank (edge u (L.label i))≤L.rank v := by
    rw [L.resourceRank_edge,max_le_iff]
    exact ⟨hu,hz⟩
  have hV : L.resourceRank (edge v (L.label i))≤L.rank v := by
    rw [L.resourceRank_edge,max_le_iff]
    exact ⟨le_rfl,hz⟩
  have hU' :=
    higher_off_anchor_before_extra_has_home L u v hu hExtra i _ huO hU
      ((higher_off_incident_edge_iff ..).mpr (Or.inr rfl))
  have hV' :=
    higher_off_anchor_before_extra_has_home L u v hu hExtra i _ hvO hV
      ((higher_off_incident_edge_iff ..).mpr (Or.inr rfl))
  exact hColour (hU'.trans hV'.symm)

#print axioms higher_off_distinct_corner_anchors_force_seed_corner
end
end JSP960.TrueFourCycle

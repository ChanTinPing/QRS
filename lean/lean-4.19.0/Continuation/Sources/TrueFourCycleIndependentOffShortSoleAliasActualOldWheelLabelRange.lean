module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldSigmaExclusions
public import TrueFourCycleIndependentOffShortSoleAliasActualWheelOfferLabels
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

private theorem off_short_old_live_edge_label_lt
    (N : ℕ) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N))
    (x y : ℕ) (h : edge x y∈G.toFinset) : x<N ∧ y<N := by
  have hL := physicalCompleteGraph_labels N (hG.subset (List.mem_toFinset.mp h))
  by_cases he : x≤y
  · simp [edge,canonicalEdge,min_eq_left he,max_eq_right he] at hL
    omega
  · have he' := (lt_of_not_ge he).le
    simp [edge,canonicalEdge,min_eq_right he',max_eq_left he'] at hL
    omega

/-- Every compact wheel label belongs to Fin N because its spoke
is a real edge of the accepted host. The extra σ corner in the
same-exit chart pays its own already live spoke, not a new draw. -/
theorem off_short_old_actual_wheel_line_in_range
    (N : ℕ) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N))
    (x s : ℕ) (R : List ℕ)
    (hSpoke : ∀ j∈s::R,edge x j∈G.toFinset) :
    ∀ j∈x::s::R,j<N := by
  intro j hj
  rcases List.mem_cons.mp hj with h|hj
  · rw [h]
    exact (off_short_old_live_edge_label_lt N G hG x s (hSpoke s List.mem_cons_self)).1
  · exact (off_short_old_live_edge_label_lt N G hG x j (hSpoke j hj)).2

theorem off_short_old_actual_extended_line_in_range
    (N : ℕ) (G : Graph) (hG : G.Sublist (physicalCompleteGraph N))
    (x z s : ℕ) (R : List ℕ) (hz : edge x z∈G.toFinset)
    (hSpoke : ∀ j∈s::R,edge x j∈G.toFinset) :
    ∀ j∈x::z::s::R,j<N := by
  intro j hj
  rcases List.mem_cons.mp hj with h|hj
  · rw [h]
    exact (off_short_old_live_edge_label_lt N G hG x z hz).1
  rcases List.mem_cons.mp hj with h|hj
  · rw [h]
    exact (off_short_old_live_edge_label_lt N G hG x z hz).2
  · exact (off_short_old_live_edge_label_lt N G hG x j (hSpoke j hj)).2

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

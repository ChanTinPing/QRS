module

public import TrueFourCycleIndependentOffFreshTerminalOrdinary
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open MeasureTheory Set JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped ENNReal BigOperators Classical
noncomputable section

/-- No common physical type restriction on the descendants. In the
cone of m only the root occurrence is raw; descendants use the original
per-type law, because n is outside this formal cone. -/
theorem off_fresh_marked_terminal_cone_laws
    (τ : Offer) (a : ℝ≥0∞) (m n : DegreeGateWordOffer)
    (hOut : ¬DegreeGateClockCone m n) :
    ∀ z,DegreeGateClockCone m z →
      degreeGateMarkedClock τ a m n z =
        if z=m then clockMeasure else degreeGateFixedTypeClock τ a z.2 := by
  intro z hz
  by_cases hm : z=m
  · subst z
    rw [ite_eq_left rfl]
    exact off_fresh_selected_clock_is_raw τ a m n m (Or.inl rfl)
  · have hn : z≠n := fun eq=>hOut (eq ▸ hz)
    rw [ite_eq_right hm]
    exact degree_gate_marked_clock_eq τ a m n z hm hn

theorem off_fresh_mark_cones_separate
    (m n : DegreeGateWordOffer)
    (hmn : ¬DegreeGateClockCone m n) (hnm : ¬DegreeGateClockCone n m) :
    Disjoint {z | DegreeGateClockCone m z} {z | DegreeGateClockCone n z} := by
  rw [Set.disjoint_left]
  intro z hz hz'
  rcases degree_gate_cone_common m n z hz hz' with he | hL | hR
  · exact hmn (Or.inl he)
  · exact hmn (Or.inr hL)
  · exact hnm (Or.inr hR)

/-- Relative cost of the two ordinary end factors after the exact
typed independent-cone product decomposition. The exact fork sign
is outside this nonnegative product. -/
theorem off_fresh_two_terminal_factor_loss
    (L R η : ℝ) (hL : L∈Icc 0 1) (hR : R∈Icc 0 1)
    (hL' : |L-1|≤η) (hR' : |R-1|≤η) :
    |L*R-1|≤2*η := by
  have hLR : L*R≤1 := ((mul_le_of_le_one_left hR.1 hL.2).trans hR.2)
  rw [abs_of_nonpos (sub_nonpos.mpr hLR)]
  have H := mul_nonneg (sub_nonneg.mpr hL.2) (sub_nonneg.mpr hR.2)
  nlinarith only [H,(abs_le.mp hL').1,(abs_le.mp hR').1]

#print axioms off_fresh_marked_terminal_cone_laws
#print axioms off_fresh_mark_cones_separate
#print axioms off_fresh_two_terminal_factor_loss
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

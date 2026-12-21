module

public import TrueFourCycleIndependentOffShortSoleAliasPositiveLength
public import BookPrivateCavitySameMStaticTrueDegreeGateHostNativeCoeffMean
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal
noncomputable section

/-- Pay actual old-tip coefficients without the false assumption
that the old marked clock is absent from all other queried rows. -/
theorem off_short_sole_alias_literal_old_absolute_cell
    (N d q l r k : ℕ) (G : Graph) (s h H : ℝ)
    (b : ℝ≥0∞) [Fact (b≤1)]
    (hs : s∈Icc (0:ℝ) 1) (hh : 0<h) (hH : 0≤H)
    (hDL : q+l+1≤d) (hDR : q+r+1≤d)
    (hCal : DegreeGatePhysicalRowCal N q G b h H)
    (A : Finset DegreeGateHostMarkedObject)
    (hA : A⊆degreeGateNativeMarkedSector N d l r k G) :
    (∑ z∈A,|degreeGateNativeMarkedCoefficient N d G s b.toReal z|)≤
      (A.card:ℝ)*(2*(H^(1+2*(l+(r-k)))*degreeGateModelQ h s*
        degreeGateForkMass h (l-k) (r-k) k 1)) := by
  calc
    _ ≤ ∑ _z∈A,2*(H^(1+2*(l+(r-k)))*degreeGateModelQ h s*
        degreeGateForkMass h (l-k) (r-k) k 1) := by
      apply Finset.sum_le_sum
      intro z hz
      exact degree_gate_native_sector_coefficient_bound N d q l r k G s h H b
        hs hh hH hDL hDR hCal z (hA hz)
    _ = _ := by simp

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

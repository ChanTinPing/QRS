module

public import TrueFourCycleIndependentOffNativeSwapCells
public import BookPrivateCavitySameMStaticTrueDegreeGateHostNativeCoeffMean
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal
noncomputable section

/-- Attach the real mixed clock weight to the physical bin cardinal.
Do not use this absolute bound on a leading signed term. -/
theorem off_native_absolute_paid_bin_of_card
    (N d q l r k : ℕ) (G : Graph) (s h H B : ℝ) (a : ℝ≥0∞)
    [Fact (a≤1)] (hs : s∈Set.Icc 0 1) (hh : 0<h) (hH : 0≤H)
    (hl : q+l+1≤d) (hr : q+r+1≤d)
    (hCal : DegreeGatePhysicalRowCal N q G a h H)
    (A : Finset DegreeGateHostMarkedObject)
    (hA : A⊆degreeGateNativeMarkedSector N d l r k G)
    (hC : (A.card:ℝ)≤B) :
    (∑ z∈A, |degreeGateNativeMarkedCoefficient N d G s a.toReal z|) ≤
      (2*(H^(1+2*(l+(r-k)))*degreeGateModelQ h s*
       degreeGateForkMass h (l-k) (r-k) k 1))*B := by
  let C := 2*(H^(1+2*(l+(r-k)))*degreeGateModelQ h s*
        degreeGateForkMass h (l-k) (r-k) k 1)
  have hQ : 0≤degreeGateModelQ h s := by unfold degreeGateModelQ; positivity
  have hTime := degree_gate_fork_mass_pos h hh (l-k) (r-k) k
  have hCp : 0≤C := by unfold C; positivity
  calc
    _ ≤ ∑ z∈A,C :=
      Finset.sum_le_sum (fun z hz=>degree_gate_native_sector_coefficient_bound
        N d q l r k G s h H a hs hh hH hl hr hCal z (hA hz))
    _ = C*(A.card:ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hC hCp

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

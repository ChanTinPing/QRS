module

public import TrueFourCycleIndependentOffShortNativeInjectiveRelativeDebt
public import TrueFourCycleIndependentOffShortActualLocalRerootRosterPrice
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival.Timeline
open scoped Classical BigOperators Topology
noncomputable section

theorem off_short_normalize_actual_local_width
    (N i d l r : ℕ) (a C h W : ℝ) (hh : 0<h) (hW₀ : 0≤W)
    (hW : W≤2*h) (hC : 0≤C)
    (hCount : guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
      (fun G=>((degreeGateNativeMarkedSector N d (l+1) (r+1) 1 G).card:ℝ))
      i 0 (physicalCompleteGraph N)≤C*((N:ℝ)*h)*W^(l+1+r)) :
    guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
      (fun G=>h⁻¹^(l+1+r)*((degreeGateNativeMarkedSector N d (l+1) (r+1) 1 G).card:ℝ))
      i 0 (physicalCompleteGraph N)≤C*((N:ℝ)*h)*2^(l+1+r) := by
  rw [guardedHostMean_mul]
  refine (mul_le_mul_of_nonneg_left hCount (by positivity)).trans ?_
  have hPow : h⁻¹^(l+1+r)*W^(l+1+r)≤(2:ℝ)^(l+1+r) := by
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ hh).mpr hW
  calc
    _ = (C*((N:ℝ)*h))*(h⁻¹^(l+1+r)*W^(l+1+r)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hPow (by positivity)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
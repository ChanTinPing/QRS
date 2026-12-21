module

public import TrueFourCycleIndependentOffShortActualReleaseLocalWidth
public import TrueFourCycleIndependentOffShortFixedHeadClockBudget
public import TrueFourCycleIndependentOffShortSameClockFactorialDebt
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped BigOperators
noncomputable section

/-- The actual upper cut on the ordered local-arm cell implies a
single common factorial tail threshold, even when an arm is empty. -/
theorem off_short_release_upper_cut_indices (J L a b : ℕ) (ha : a≤L) (hb : b≤L) :
    (range (J+1)).filter (fun k=>J<k+1+a+b) ⊆
      (range (J+1)).filter (fun k=>J-2*L≤k) := by
  intro k hk
  obtain ⟨hR,hK⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨hR,by omega⟩

/-- The two literal finite-cut removals can be charged to the relaxation
budget, without counting either again as the exponential kernel tail.
The head is charged even at B=0 and the upper boundary is non-strict
in k >= J-2L. -/
theorem off_short_release_two_finite_cut_costs
    (B J L a b : ℕ) (ha : a≤L) (hb : b≤L)
    (h S ζ : ℝ) (hh : 1≤h) (hS : 0≤S) (hζ : 0≤ζ)
    (hSmall : ζ*S≤1) (hClock : 2*S=Real.log (1+2*h)) :
    let x := S*(2*(1+ζ))
    (∑ k∈(range (J+1)).filter (fun k=>k<B),x^k/(k.factorial:ℝ))+
      (∑ k∈(range (J+1)).filter (fun k=>J<k+1+a+b),x^k/(k.factorial:ℝ))≤
      (B:ℝ)*(max 1 x)^B+(2:ℝ)⁻¹^(J-2*L)*(9*Real.exp 4)*h^2 := by
  intro x
  have hx : 0≤x := by unfold x; positivity
  apply add_le_add
  · exact (Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk=>Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
      (fun k _ _=>by positivity)).trans (off_short_fixed_head_clock_budget B x hx)
  · exact (Finset.sum_le_sum_of_subset_of_nonneg
      (off_short_release_upper_cut_indices J L a b ha hb)
      (fun k _ _=>by positivity)).trans
      (off_short_same_clock_factorial_debt (J-2*L) (J+1) h S ζ hh hS hζ hSmall hClock)

end
end JSP960.TrueFourCycle

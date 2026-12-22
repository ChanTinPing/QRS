module

public import CriticalQueryTrueResidualSimplePaths
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Full prefix seed roster for the rooted simple three-step test.
This uses the codegree of all distinct pairs, even absent edges. -/
theorem residual_simple_three_paths_prefix_bounds (G : SimpleGraph V) [DecidableRel G.Adj]
    (x z : V) (hxz : x≠z) (dMinus dPlus cMinus cPlus : ℝ)
    (hd₁ : dMinus≤degreeReal G z) (hd₂ : degreeReal G z≤dPlus)
    (hc₀ : 1≤cMinus) (hc₁ : 0≤cPlus)
    (hC : ∀ u,u≠x → cMinus≤residualRawTwoWalks G u x ∧
      residualRawTwoWalks G u x≤cPlus) :
    (dMinus-1)*(cMinus-1)≤residualSimpleThreePaths G x z ∧
    residualSimpleThreePaths G x z≤dPlus*cPlus := by
  let C := (neighbors G z).erase x
  let h := fun u=>hostHits G u (neighbors G x)
  have hLower (u : V) (hu : u∈C) : cMinus-1≤(((h u).erase z).card:ℝ) := by
    have hc := (hC u (mem_erase.mp hu).1).1
    change cMinus≤((h u).card:ℝ) at hc
    have hd : (h u).card≤((h u).erase z).card+1 := by
      by_cases hz : z∈h u
      · rw [card_erase_of_mem hz]; omega
      · rw [erase_eq_of_notMem hz]; omega
    have hd' : ((h u).card:ℝ)≤(((h u).erase z).card:ℝ)+1 := by exact_mod_cast hd
    linarith only [hc,hd']
  have hUpper (u : V) (hu : u∈C) : (((h u).erase z).card:ℝ)≤cPlus := by
    have hc := (hC u (mem_erase.mp hu).1).2
    change ((h u).card:ℝ)≤cPlus at hc
    exact (show (((h u).erase z).card:ℝ)≤((h u).card:ℝ) by
      exact_mod_cast card_le_card (erase_subset z (h u))).trans hc
  have hDC : dMinus-1≤(C.card:ℝ) := by
    have h : (neighbors G z).card≤C.card+1 := by
      unfold C
      by_cases hz : x∈neighbors G z
      · rw [card_erase_of_mem hz]; omega
      · rw [erase_eq_of_notMem hz]; omega
    have hh : degreeReal G z≤(C.card:ℝ)+1 := by
      unfold degreeReal
      exact_mod_cast h
    linarith only [hd₁,hh]
  have hEC : (C.card:ℝ)≤dPlus := by
    have h : (C.card:ℝ)≤degreeReal G z := by
      unfold C degreeReal
      exact_mod_cast card_le_card (erase_subset x (neighbors G z))
    exact h.trans hd₂
  unfold residualSimpleThreePaths
  rw [ite_eq_right hxz]
  constructor
  · refine (mul_le_mul_of_nonneg_right hDC (by linarith only [hc₀])).trans ?_
    simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum hLower)
  · refine (sum_le_sum hUpper).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hEC hc₁

end
end JSP960.CriticalQuery.FixedSample


module

public import SATEnergyOrdinarySeries
public import Response.SATModel.Orbit
@[expose] public section

/-!
# A finite partial moment budget gives the entire positive series tail

The selected inverse moment bounds each finite positive moment sum.
No limit or rounding requirement is imposed on the tail moments.
-/
noncomputable section
open scoped Classical BigOperators
open MeasureTheory Finset Response.ER Response.SAT
namespace Response.SATModel.EnergyBridge

theorem physical_moment_partialSum (ρ : Law) (j : ℕ)
    (h : Response.SAT.Regular ρ ∧ Response.SATModel.invMoment ρ≤5) :
    (∑ i∈range (j+1),moment ρ (i+1))≤4 := by
  have hb := Response.SATModel.power_budget.mpr h (j+1+1)
  have hz : Response.SATModel.moment ρ 0=1 := by simp [Response.SATModel.moment]
  rw [sum_range_succ',hz] at hb
  linarith

theorem ordinaryCumulative_integral (ρ : Law) (j : ℕ) :
    (∫ z : UnitInterval,ordinaryCumulative j z.val ∂ρ.toMeasure) =
      (∑ i∈range (j+1),moment ρ (i+1))-((j:ℝ)+1)*moment ρ (j+2) := by
  simp_rw [ordinaryCumulative_closed]
  rw [integral_sub,integral_const_mul,integral_finsetSum]
  · rfl
  · intro i _
    exact Response.SAT.compact_int (continuous_subtypeVal.pow _)
  · exact Response.SAT.compact_int (continuous_finsetSum _ (fun i _ => continuous_subtypeVal.pow _))
  · have hpow : Continuous (fun z : UnitInterval => z.val^(j+2)) :=
      continuous_subtypeVal.pow (j+2)
    exact Response.SAT.compact_int (continuous_const.mul hpow)

#print axioms physical_moment_partialSum
#print axioms ordinaryCumulative_integral
end Response.SATModel.EnergyBridge

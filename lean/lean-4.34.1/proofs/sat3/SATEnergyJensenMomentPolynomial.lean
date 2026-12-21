module

public import SATEnergyPolynomialDilation
@[expose] public section

/-! Put the existing exact diluted cumulative estimate in coefficient
form for direct use by the rational interval rows. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Finset Response.ER Response.SAT
namespace Response.SATModel.EnergyBridge

def jensenMono (q : ℝ) (j k r : ℕ) : ℝ :=
  cumulativeCoeff j*q^3*((j+k+3).choose k:ℝ)*(1-q)^k*
    (-1:ℝ)^r*((k+2).choose r:ℝ)/((j+r+1:ℕ):ℝ)

theorem jensenLowerPoly_read (P : Law) (q : ℝ) (m j : ℕ) (hq : 0<q) (h₁ : q≤1) :
    (∑ k∈range (m+1),∑ r∈range (k+3),jensenMono q j k r*moment P (j+r+1)) ≤
      ∫ V : UnitInterval,cumulativeCompl j (warp q V.val) ∂P.toMeasure := by
  refine (le_of_eq ?_).trans (dilutedCumulative_expectation P j m hq h₁)
  apply sum_congr rfl
  intro k _
  rw [mul_sum]
  apply sum_congr rfl
  intro r _
  unfold jensenMono
  rw [show j+3+k=j+k+3 by omega]
  ring

#print axioms jensenLowerPoly_read
end Response.SATModel.EnergyBridge
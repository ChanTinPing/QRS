module

public import SATEnergyJensenSeriesBound
@[expose] public section

/-! The positive series is exactly the diluted scalar/sibling average
in the squared physical derivative. This step uses the true stationary
scalar product prior, not independence of the two arms and V. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Finset Set Response.ER Response.SAT
namespace Response.SATModel.EnergyBridge

def ordinaryDerivativeRead (t z : ℝ) : ℝ := z*(1-z)/(1-t*z)^2
def dilutedDerivativeRead (t z : ℝ) : ℝ := ((1-warp witnessQ z)/(1-t*warp witnessQ z))^3

def witnessScalarRead (x b z : ℝ) : ℝ :=
  b^2/(1-x*b)*(ordinaryDerivativeRead (x*b) z+(308/1000:ℝ)*dilutedDerivativeRead (x*b) z)

theorem witnessScalarRead_hasSum {x : ℝ} (hx : x∈Set.Ico 0 1)
    (b z : UnitInterval) :
    HasSum (fun j => x^j*(b.val^(j+2)*witnessReadCoeff j z))
      (witnessScalarRead x b.val z.val) := by
  have ht : x*b.val ∈ Set.Ico 0 1 :=
    ⟨mul_nonneg hx.1 b.property.1,(mul_le_of_le_one_right hx.1 b.property.2).trans_lt hx.2⟩
  have hA := ordinary_cumulative_series z.property ht
  have hB := inverseCube_cumulative_series (warp_unit (by norm_num : 0<witnessQ) z.property) ht
  have h := (hA.add (hB.mul_left (308/1000:ℝ))).mul_left (b.val^2)
  convert h using 1
  · ext j
    unfold witnessReadCoeff
    simp only [mul_pow,pow_add]
    ring
  · unfold witnessScalarRead ordinaryDerivativeRead dilutedDerivativeRead
    ring

theorem witnessScalarRead_eq_series (ρ : Law) {x : ℝ} (hx : x∈Set.Ico 0 1) :
    (∫ z : UnitInterval×UnitInterval,witnessScalarRead x z.1.val z.2.val ∂independent ρ ρ) =
      ∑' j,x^j*witnessCoeff ρ j := by
  simp_rw [← (witnessScalarRead_hasSum hx _ _).tsum_eq]
  exact weightedMomentSeries ρ hx witnessReadCoeff witnessReadCoeff_continuous
    (fun j z => (witnessCoeff_bounds j z).1) (fun j z => (witnessCoeff_bounds j z).2)

theorem witnessScalarRead_certified (ρ : Law) (hp : ρ ∈ Response.SATModel.Field.Box)
    (hBudget : Regular ρ ∧ Response.SATModel.invMoment ρ≤5) {x : ℝ} (hx : x∈Set.Ico 0 1) :
    (12801/1000:ℝ)*(1-x)*
      (∫ z : UnitInterval×UnitInterval,witnessScalarRead x z.1.val z.2.val ∂independent ρ ρ) ≤ (996/1000:ℝ) := by
  rw [witnessScalarRead_eq_series ρ hx]
  exact witness_series_bound ρ hp hBudget hx

#print axioms witnessScalarRead_eq_series
#print axioms witnessScalarRead_certified
end Response.SATModel.EnergyBridge
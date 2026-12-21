module

public import Response.Observation.Series
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section
open MeasureTheory Filter Real
noncomputable section
namespace Response.Observation

def adjusted (z u : ℝ) := (logCost (1-z) + z) / (1-u)
def point (i : ℕ × ℕ) (z u : ℝ) := coeff i.1 * z^(i.1+2) * u^i.2

set_option maxHeartbeats 800000 in
theorem adjusted_series {z u : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Ico (0:ℝ) 1) :
    HasSum (fun i => point i z u) (adjusted z u) := by
  have hh := log_series hz
  have hr := hasSum_geometric_of_lt_one hu.1 hu.2
  rw [adjusted,div_eq_mul_inv]
  exact hh.mul hr (summable_mul_of_summable_norm hh.summable.norm hr.summable.norm)

theorem integrated {X : Type} [MeasurableSpace X] {μ : Measure X}
    {z u x : X → ℝ} (hz : Measurable z) (hu : Measurable u)
    (ha : ∀ᵐ w ∂μ, z w ∈ Set.Icc (0:ℝ) 1 ∧ 0 ≤ u w ∧ u w ≤ x w ∧ x w < 1)
    (hx : Integrable (fun w => (1-x w)⁻¹) μ) :
    HasSum (fun i => ∫ w, point i (z w) (u w) ∂μ)
      (∫ w, adjusted (z w) (u w) ∂μ) := by
  have hb : ∀ᵐ w ∂μ, HasSum (fun i => point i 1 (x w)) ((1-x w)⁻¹) := by
    filter_upwards [ha] with w hw
    simpa [adjusted,logCost] using adjusted_series (z := 1) (by simp)
      (u := x w) ⟨hw.2.1.trans hw.2.2.1,hw.2.2.2⟩
  apply hasSum_integral_of_dominated_convergence (fun i w => point i 1 (x w))
  · intro i
    exact (show Measurable (fun w => point i (z w) (u w)) by unfold point; fun_prop).aestronglyMeasurable
  · intro i
    filter_upwards [ha] with w hw
    obtain ⟨⟨h1,h2⟩,h3,h4,_⟩ := hw
    unfold point coeff
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 h2 _) (by positivity))
      (pow_le_pow_left₀ h3 h4 _) (by positivity) (by positivity)
  · exact hb.mono fun _ h => h.summable
  · exact hx.congr (hb.mono fun _ h => h.tsum_eq.symm)
  filter_upwards [ha] with w hw
  exact adjusted_series hw.1 ⟨hw.2.1,hw.2.2.1.trans_lt hw.2.2.2⟩
end Response.Observation

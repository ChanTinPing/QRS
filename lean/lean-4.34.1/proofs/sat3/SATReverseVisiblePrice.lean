module

public import SATReverseVisibleTest
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory BoundedContinuousFunction
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.ER Filter Set
namespace Response.SATModel.ReverseReport

variable {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
variable {X : A → ℝ} {Y : ℕ → A → ℝ}

theorem test_price (hX : Measurable X) (hy : ∀ n,Measurable (Y n))
    (hx : ∀ x,X x ∈ Icc 0 1) (hyr : ∀ n x,Y n x ∈ Icc 0 1)
    (h : Tendsto (fun n=>∫ x,|X x-Y n x| ∂μ) atTop (𝓝 0))
    {W : ℝ → ℝ} (hw : Measurable W) (hi : Integrable (fun x=>W (X x)) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ →ᵇ ℝ, ∀ᶠ n in atTop,
      (∫⁻ x, ENNReal.ofReal |W (X x)-g (Y n x)| ∂μ) ≤ ENNReal.ofReal ε := by
  have hu : Integrable W (μ.map X) :=
    (integrable_map_measure hw.aestronglyMeasurable hX.aemeasurable).mpr hi
  obtain ⟨g,hg,_⟩ := hu.exists_boundedContinuous_integral_sub_le (half_pos hε)
  have hgm : Measurable (fun t=>‖W t - g t‖) := (hw.sub g.continuous.measurable).norm
  rw [integral_map hX.aemeasurable hgm.aestronglyMeasurable] at hg
  simp only [Real.norm_eq_abs] at hg
  refine ⟨g,?_⟩
  filter_upwards [test_approximates μ hX hy hx hyr h g (half_pos hε)] with n hn
  have h1 := (hi.sub (test_integrable μ hX g)).abs
  have h2 := ((test_integrable μ hX g).sub (test_integrable μ (hy n) g)).abs
  have h3 := (hi.sub (test_integrable μ (hy n) g)).abs
  erw [←ofReal_integral_eq_lintegral_ofReal h3 (.of_forall fun _=>abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (integral_mono h3 (h1.add h2) (fun x=>abs_sub_le _ (g (X x)) _)).trans ?_
  erw [integral_add h1 h2]
  exact (add_le_add hg hn).trans_eq (add_halves ε)

theorem compare_product {x y : ℝ} {z : ℝ≥0∞} (hz : z ≤ 2) :
    ENNReal.ofReal x*z ≤ ENNReal.ofReal y*z + 2*ENNReal.ofReal |x-y| := by
  have ht : x ≤ y + |x-y| := by linarith [le_abs_self (x-y)]
  refine (mul_le_mul_left ((ENNReal.ofReal_le_ofReal ht).trans ENNReal.ofReal_add_le) _).trans ?_
  rw [add_mul]
  exact add_le_add le_rfl ((mul_le_mul_right hz _).trans_eq (mul_comm _ _))

omit [IsProbabilityMeasure μ] in
theorem forward_compare {D : A → ℝ≥0∞} (hd : ∀ x,D x ≤ 2)
    {x y : A → ℝ} (hx : Measurable x) (hy : Measurable y)
    {δ : ℝ≥0∞} (hc : (∫⁻ t, ENNReal.ofReal |x t-y t| ∂μ) ≤ δ) :
    (∫⁻ t, ENNReal.ofReal (x t)*D t ∂μ) ≤
      (∫⁻ t, ENNReal.ofReal (y t)*D t ∂μ) + 2*δ := by
  have he : Measurable (fun t=>ENNReal.ofReal |x t-y t|) := ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hx.sub hy))
  refine (lintegral_mono fun t=>compare_product (x:=x t) (y:=y t) (hd t)).trans ?_
  have ht : Measurable (fun t=>2*ENNReal.ofReal |x t-y t|) := measurable_const.mul he
  rw [lintegral_add_right _ ht,lintegral_const_mul _ he]
  exact add_le_add le_rfl (mul_le_mul_right hc _)

#print axioms test_price
#print axioms forward_compare
end Response.SATModel.ReverseReport

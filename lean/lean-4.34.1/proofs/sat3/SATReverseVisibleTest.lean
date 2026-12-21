module

public import SATReverseConditionalShift
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
@[expose] public section

/-! A forward label which estimates a single field in L1 also
prices every integrable measurable function of the field. Uniformity
is over all posterior readouts, not over arbitrary weights. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory BoundedContinuousFunction
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.ER Filter Set
namespace Response.SATModel.ReverseReport

open NorthRoundState
variable {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
variable {X : A → ℝ} {Y : ℕ → A → ℝ}

theorem test_slope (g : ℝ →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ,0 ≤ M ∧ ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
      |g x - g y| ≤ ε + M * |x-y| := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (s:=Icc (0:ℝ) 1) g.continuous.continuousOn) ε hε
  refine ⟨(2*‖g‖)/δ,by positivity,fun x hx y hy=>?_⟩
  rcases lt_or_ge |x-y| δ with h|h
  · have ht := hd x hx y hy (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at ht
    exact ht.le.trans (le_add_of_nonneg_right (by positivity))
  · have hxg : |g x| ≤ ‖g‖ := by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm x
    have hyg : |g y| ≤ ‖g‖ := by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm y
    calc
      |g x - g y| ≤ |g x| + |g y| := abs_sub _ _
      _ ≤ 2*‖g‖ := by linarith
      _ = 2*‖g‖/δ * δ := (div_mul_cancel₀ _ hδ.ne').symm
      _ ≤ ε + 2*‖g‖/δ * |x-y| := le_add_of_nonneg_of_le hε.le
        (mul_le_mul_of_nonneg_left h (by positivity))

theorem test_integrable {Z : A → ℝ} (hZ : Measurable Z) (g : ℝ →ᵇ ℝ) :
    Integrable (fun x=>g (Z x)) μ :=
  Integrable.of_bound (g.continuous.measurable.comp hZ).aestronglyMeasurable ‖g‖
    (.of_forall (fun x=>g.norm_coe_le_norm (Z x)))

theorem test_approximates (hX : Measurable X) (hy : ∀ n,Measurable (Y n))
    (hx : ∀ x,X x ∈ Icc 0 1) (hyr : ∀ n x,Y n x ∈ Icc 0 1)
    (h : Tendsto (fun n=>∫ x,|X x-Y n x| ∂μ) atTop (𝓝 0))
    (g : ℝ →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∫ x,|g (X x)-g (Y n x)| ∂μ) ≤ ε := by
  obtain ⟨M,_,hM⟩ := test_slope g (half_pos hε)
  have ht := h.const_mul M
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε))] with n hn
  have hi := ((integrable_unit_variable μ hX hx).sub
    (integrable_unit_variable μ (hy n) (hyr n))).abs
  have hj := ((test_integrable μ hX g).sub (test_integrable μ (hy n) g)).abs
  refine (integral_mono hj ((integrable_const (ε/2)).add (hi.const_mul M))
    (fun x=>hM _ (hx x) _ (hyr n x))).trans ?_
  erw [integral_add (integrable_const (ε/2)) (hi.const_mul M), integral_const, probReal_univ, one_smul,integral_const_mul]
  exact (add_le_add le_rfl hn.le).trans_eq (add_halves ε)

#print axioms test_approximates
end Response.SATModel.ReverseReport

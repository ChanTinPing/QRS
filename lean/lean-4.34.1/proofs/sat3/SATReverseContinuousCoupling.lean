module

public import SATReverseCompatibility
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace Response.SATModel.ReverseReport
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

def meanCompatInt (μ : Measure Ω) (y : Ω → ℝ) (x : ℝ) : ℝ :=
  ∫ ω, compat x (y ω) ∂μ

def displacementInt (μ : Measure Ω) (y z : Ω → ℝ) : ℝ :=
  ∫ ω, |y ω-z ω| ∂μ

theorem compat_integrable (μ : Measure Ω) [IsFiniteMeasure μ] (y : Ω → ℝ)
    (hy : Measurable y) (hb : ∀ᵐ ω ∂μ, 0 ≤ y ω ∧ y ω ≤ 1)
    {x δ : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) (hxδ : x ≤ 1-δ) :
    Integrable (fun ω => compat x (y ω)) μ := by
  have hm : Measurable (fun ω => compat x (y ω)) := by
    unfold compat
    exact (measurable_const.sub (measurable_const.mul hy)).inv
  refine (integrable_const (δ⁻¹)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hb] with ω h
  have hh := compat_bounds hδ hx hxδ h.1 h.2
  rw [Real.norm_eq_abs,abs_of_nonneg ((show (0:ℝ) ≤ 1 by norm_num).trans hh.1)]
  exact hh.2

theorem displacement_integrable (μ : Measure Ω) [IsFiniteMeasure μ] (y z : Ω → ℝ)
    (hy : Measurable y) (hz : Measurable z)
    (hb : ∀ᵐ ω ∂μ, (0 ≤ y ω ∧ y ω ≤ 1) ∧ (0 ≤ z ω ∧ z ω ≤ 1)) :
    Integrable (fun ω => |y ω-z ω|) μ := by
  have hm : Measurable (fun ω => |y ω-z ω|) :=
    continuous_abs.measurable.comp (hy.sub hz)
  refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [hb] with ω h
  rw [Real.norm_eq_abs,abs_abs]
  exact abs_le.mpr ⟨by linarith [h.1.1,h.2.2],by linarith [h.1.2,h.2.1]⟩

theorem meanCompatInt_one_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (y : Ω → ℝ) (hy : Measurable y) (hb : ∀ᵐ ω ∂μ, 0 ≤ y ω ∧ y ω ≤ 1)
    {x δ : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) (hxδ : x ≤ 1-δ) :
    1 ≤ meanCompatInt μ y x := by
  have h := integral_mono_ae (integrable_const (1:ℝ))
    (compat_integrable μ y hy hb hδ hx hxδ) (by
      filter_upwards [hb] with ω h
      exact (compat_bounds hδ hx hxδ h.1 h.2).1)
  simpa [meanCompatInt] using h

theorem abs_meanInt_le (μ : Measure Ω) (f g : Ω → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) (h : ∀ᵐ ω ∂μ, |f ω| ≤ g ω) :
    |∫ ω, f ω ∂μ| ≤ ∫ ω, g ω ∂μ := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm f).trans (integral_mono_ae hf.norm hg ?_)
  filter_upwards [h] with ω hh
  simpa only [Real.norm_eq_abs] using hh

theorem meanCompatInt_right (μ : Measure Ω) [IsProbabilityMeasure μ] (y z : Ω → ℝ)
    (hy : Measurable y) (hz : Measurable z)
    (hb : ∀ᵐ ω ∂μ, (0 ≤ y ω ∧ y ω ≤ 1) ∧ (0 ≤ z ω ∧ z ω ≤ 1))
    {x δ : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) (hxδ : x ≤ 1-δ) :
    |meanCompatInt μ y x - meanCompatInt μ z x| ≤ δ⁻¹ ^ 2 * displacementInt μ y z := by
  have hyi := compat_integrable μ y hy (hb.mono fun _ h=>h.1) hδ hx hxδ
  have hzi := compat_integrable μ z hz (hb.mono fun _ h=>h.2) hδ hx hxδ
  have hd := displacement_integrable μ y z hy hz hb
  unfold meanCompatInt displacementInt
  rw [← integral_sub hyi hzi,← integral_const_mul]
  exact abs_meanInt_le μ _ _ (hyi.sub hzi) (hd.const_mul _) (by
    filter_upwards [hb] with ω h
    exact compat_change_right_le hδ hx hxδ h.1.1 h.1.2 h.2.1 h.2.2)

theorem meanCompatInt_left (μ : Measure Ω) [IsProbabilityMeasure μ] (y : Ω → ℝ)
    (hy : Measurable y) (hb : ∀ᵐ ω ∂μ, 0 ≤ y ω ∧ y ω ≤ 1)
    {x t δ : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) (hxδ : x ≤ 1-δ)
    (ht : 0 ≤ t) (htδ : t ≤ 1-δ) :
    |meanCompatInt μ y x - meanCompatInt μ y t| ≤ δ⁻¹ ^ 2 * |x-t| := by
  have hi := compat_integrable μ y hy hb hδ hx hxδ
  have hj := compat_integrable μ y hy hb hδ ht htδ
  unfold meanCompatInt
  rw [← integral_sub hi hj]
  have hh := abs_meanInt_le μ (fun ω => compat x (y ω) - compat t (y ω))
    (fun _ => δ⁻¹ ^ 2 * |x-t|) (hi.sub hj) (integrable_const _) (by
      filter_upwards [hb] with ω h
      exact compat_change_left_le hδ hx hxδ ht htδ h.1 h.2)
  simpa using hh

theorem meanCompatInt_rectangle (μ : Measure Ω) [IsProbabilityMeasure μ] (y z : Ω → ℝ)
    (hy : Measurable y) (hz : Measurable z)
    (hb : ∀ᵐ ω ∂μ, (0 ≤ y ω ∧ y ω ≤ 1) ∧ (0 ≤ z ω ∧ z ω ≤ 1))
    {x t δ : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) (hxδ : x ≤ 1-δ)
    (ht : 0 ≤ t) (htδ : t ≤ 1-δ) :
    |(meanCompatInt μ y x - meanCompatInt μ z x) - (meanCompatInt μ y t - meanCompatInt μ z t)| ≤
      δ⁻¹ ^ 4 * |x-t| * displacementInt μ y z := by
  have hxy := compat_integrable μ y hy (hb.mono fun _ h=>h.1) hδ hx hxδ
  have hxz := compat_integrable μ z hz (hb.mono fun _ h=>h.2) hδ hx hxδ
  have hty := compat_integrable μ y hy (hb.mono fun _ h=>h.1) hδ ht htδ
  have htz := compat_integrable μ z hz (hb.mono fun _ h=>h.2) hδ ht htδ
  have hd := displacement_integrable μ y z hy hz hb
  have hL : Integrable (fun ω => compat x (y ω) - compat x (z ω)) μ := hxy.sub hxz
  have hR : Integrable (fun ω => compat t (y ω) - compat t (z ω)) μ := hty.sub htz
  unfold meanCompatInt displacementInt
  rw [← integral_sub hxy hxz,← integral_sub hty htz,← integral_sub hL hR,← integral_const_mul]
  exact abs_meanInt_le μ _ _ (hL.sub hR) (hd.const_mul _) (by
    filter_upwards [hb] with ω h
    exact compat_rectangle_le hδ hx hxδ ht htδ h.1.1 h.1.2 h.2.1 h.2.2)

/-- The same coupled contrast for arbitrary probability laws on real
reverse fields (including continuous laws). Only the displacement
integral of the actual coupling is charged. -/
theorem centered_meanCompatInt (μ : Measure Ω) [IsProbabilityMeasure μ] (y z : Ω → ℝ)
    (hy : Measurable y) (hz : Measurable z)
    (hb : ∀ᵐ ω ∂μ, (0 ≤ y ω ∧ y ω ≤ 1) ∧ (0 ≤ z ω ∧ z ω ≤ 1))
    {x t δ : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) (hxδ : x ≤ 1-δ)
    (ht : 0 ≤ t) (htδ : t ≤ 1-δ) :
    |meanCompatInt μ y x -
        (meanCompatInt μ y t / meanCompatInt μ z t) * meanCompatInt μ z x| ≤
      2 * δ⁻¹ ^ 4 * |x-t| * displacementInt μ y z := by
  let f := meanCompatInt μ z
  let g := meanCompatInt μ y
  have hpos : 1 ≤ f t := meanCompatInt_one_le μ z hz (hb.mono fun _ h => h.2) hδ ht htδ
  have hpt : 0 < f t := (by norm_num : (0:ℝ)<1).trans_le hpos
  have he : g x - (g t / f t) * f x =
      ((g x - f x) - (g t - f t)) + (g t-f t)*((f t-f x)/f t) := by
    field_simp [hpt.ne']; ring
  have hleft : |f t-f x| ≤ δ⁻¹^2*|x-t| := by
    rw [abs_sub_comm]
    exact meanCompatInt_left μ z hz (hb.mono fun _ h=>h.2) hδ hx hxδ ht htδ
  have hright : |g t-f t| ≤ δ⁻¹^2*displacementInt μ y z :=
    meanCompatInt_right μ y z hy hz hb hδ ht htδ
  have hD : 0 ≤ displacementInt μ y z := integral_nonneg (fun _ => abs_nonneg _)
  change |g x - (g t/f t)*f x| ≤ _
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_div,abs_of_pos hpt]
  calc
    _ ≤ δ⁻¹^4*|x-t| * displacementInt μ y z +
        (δ⁻¹^2*displacementInt μ y z)*(δ⁻¹^2*|x-t|) := by
      apply add_le_add
      · exact meanCompatInt_rectangle μ y z hy hz hb hδ hx hxδ ht htδ
      · apply mul_le_mul hright _ (div_nonneg (abs_nonneg _) hpt.le)
          (mul_nonneg (sq_nonneg _) hD)
        exact (div_le_self (abs_nonneg _) hpos).trans hleft
    _ = _ := by ring

end
end Response.SATModel.ReverseReport

#print axioms Response.SATModel.ReverseReport.centered_meanCompatInt

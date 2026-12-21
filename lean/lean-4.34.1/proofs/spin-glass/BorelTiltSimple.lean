module

public import BorelTiltKernel
@[expose] public section

/-! # Exact reduction of a simple measurable image to a finite probability vector -/

namespace BorelTilt
open MeasureTheory Real
noncomputable section

variable {I : Type} [Fintype I] {Ω : Type*} [MeasurableSpace Ω]

def mass (μ : Measure Ω) (S : SimpleFunc Ω (I → ℝ)) (i : S.range) :=
  μ.real (S ⁻¹' {i.val})

omit [Fintype I] in
theorem mass_nonneg (μ : Measure Ω) (S : SimpleFunc Ω (I → ℝ)) (i : S.range) :
    0 ≤ mass μ S i := measureReal_nonneg

theorem image_ball (S : SimpleFunc Ω (I → ℝ)) (hs : ∀ u, S u ∈ ball I)
    (i : S.range) : ∑ j, (i.val j)^2 ≤ 1 := by
  obtain ⟨x,hx⟩ := SimpleFunc.mem_range.mp i.property
  rw [← hx]
  exact hs x

variable (μ : Measure Ω) [IsProbabilityMeasure μ] (S : SimpleFunc Ω (I → ℝ))

omit [Fintype I] in
theorem single_simple (f : (I → ℝ) → ℝ) :
    (∫ u, f (S u) ∂μ) = ∑ i : S.range, mass μ S i * f i.val := by
  classical
  let g (i : S.range) := (S ⁻¹' {i.val}).indicator (fun _ => f i.val)
  have e (x : Ω) : f (S x) = ∑ i : S.range, g i x := by
    let k : S.range := ⟨S x,S.mem_range_self x⟩
    rw [Finset.sum_eq_single k]
    · simp [g, k]
    · intro i _ h
      exact Set.indicator_of_notMem (show x ∉ S ⁻¹' {i.val} by
        intro hx
        exact h (Subtype.ext (show S x = i.val from hx).symm)) _
    · simp
  simp_rw [e]
  rw [integral_finsetSum _ (fun i _ =>
    (integrable_const (f i.val)).indicator (S.measurableSet_fiber i.val))]
  exact Finset.sum_congr rfl fun i _ =>
    (integral_indicator_const _ (S.measurableSet_fiber i.val)).trans (smul_eq_mul _ _)

omit [Fintype I] in
theorem mass_total : ∑ i, mass μ S i = 1 := by
  simpa using (single_simple μ S (fun _ => 1)).symm

theorem pair_simple (hs : ∀ u, S u ∈ ball I) (v : ℝ) (x : I → ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) :
    pair μ S v x f =
      FiniteField.pair (FiniteField.tilt (mass μ S) Subtype.val v x)
      (fun z => f (FiniteField.q (I := I) Subtype.val z.1 z.2)) := by
  have hi := pair_integrable S.measurable (ae_of_all μ hs) (continuous_kernel v x hf)
  rw [pair_ratio, integral_prod _ hi]
  have hi' (u : Ω) := single_simple μ S (fun y => kernel v x f (S u,y))
  simp_rw [hi']
  rw [single_simple μ S (fun y => ∑ i : S.range, mass μ S i * kernel v x f (y,i.val)),
    partition, single_simple μ S (weight v x), FiniteField.pair, Covariance.mean,
    Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [kernel, FiniteField.q, overlap, Covariance.base, FiniteField.tilt,
    Covariance.law, Covariance.norm, Covariance.ray, weight]
  ring

theorem log_simple (hs : ∀ u, S u ∈ ball I) (v a : ℝ) (x : I → ℝ) :
    log (pair μ S v x (fun t => exp (-a*t))) =
      Covariance.free (FiniteField.tilt (mass μ S) Subtype.val v x)
      (FiniteField.tilt (mass μ S) Subtype.val v x)
      (FiniteField.q (I := I) Subtype.val) a := by
  rw [pair_simple μ S hs v x (by fun_prop), FiniteField.pair, Covariance.mean,
    Fintype.sum_prod_type]
  rfl

end
end BorelTilt

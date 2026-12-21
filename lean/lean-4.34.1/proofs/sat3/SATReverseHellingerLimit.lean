module

public import SATReverseHellingerPath
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section

/-! Uniform interior charge bounds extend to endpoint realizations in
a finite path counting measure. No positive lower bound on a field or
the length of the truncation is added. -/
noncomputable section
open scoped Topology
open Set MeasureTheory Filter Real
namespace Response.SATModel.ReverseReport

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem bernRootSq_bounded {x y : ℝ} (hx : x∈Icc 0 1) (hy : y∈Icc 0 1) :
    0≤bernRootSq x y ∧ bernRootSq x y≤2 := by
  have hs (v : ℝ) (hv : v∈Icc 0 1) : √v∈Icc 0 1 :=
    ⟨Real.sqrt_nonneg _,by simpa using Real.sqrt_le_sqrt hv.2⟩
  have ht (v : ℝ) (hv : v∈Icc 0 1) : 1-v∈Icc 0 1 :=
    ⟨sub_nonneg.mpr hv.2,sub_le_self _ hv.1⟩
  have hB (u v : ℝ) (hu : u∈Icc 0 1) (hv : v∈Icc 0 1) : (u-v)^2≤1 := by
    have hT : |u-v|≤1 := abs_le.mpr ⟨by linarith only [hu.1,hv.2],by linarith only [hu.2,hv.1]⟩
    simpa only [sq_abs,one_pow] using (pow_le_pow_left₀ (abs_nonneg _) hT 2)
  refine ⟨add_nonneg (sq_nonneg _) (sq_nonneg _),?_⟩
  have h := add_le_add (hB _ _ (hs _ hx) (hs _ hy)) (hB _ _ (hs _ (ht _ hx)) (hs _ (ht _ hy)))
  simpa only [bernRootSq,one_add_one_eq_two] using h

theorem bernRootSq_endpoint_le {X Y : ℕ → Ω → ℝ} {X0 Y0 : Ω → ℝ} {B : ℝ}
    (hX : ∀ n,Measurable (X n)) (hY : ∀ n,Measurable (Y n))
    (hRange : ∀ n,∀ᵐ z ∂μ,X n z∈Icc 0 1 ∧ Y n z∈Icc 0 1)
    (hLim : ∀ᵐ z ∂μ,Tendsto (fun n => X n z) atTop (𝓝 (X0 z)) ∧
      Tendsto (fun n => Y n z) atTop (𝓝 (Y0 z)))
    (hMean : ∀ n, (∫ z,bernRootSq (X n z) (Y n z) ∂μ)≤B) :
    (∫ z,bernRootSq (X0 z) (Y0 z) ∂μ)≤B := by
  have he : Tendsto (fun n => ∫ z,bernRootSq (X n z) (Y n z) ∂μ) atTop
      (𝓝 (∫ z,bernRootSq (X0 z) (Y0 z) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2:ℝ)) (fun n => ?_)
      (integrable_const _) (fun n => ?_) ?_
    · apply Measurable.aestronglyMeasurable
      unfold bernRootSq
      have h₁ := hX n
      have h₂ := hY n
      fun_prop
    · filter_upwards [hRange n] with z hz
      have h := bernRootSq_bounded hz.1 hz.2
      simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
    · filter_upwards [hLim] with z hz
      have h1 := (Real.continuous_sqrt.tendsto _).comp hz.1
      have h2 := (Real.continuous_sqrt.tendsto _).comp hz.2
      have hone : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have h3 := (Real.continuous_sqrt.tendsto _).comp (hone.sub hz.1)
      have h4 := (Real.continuous_sqrt.tendsto _).comp (hone.sub hz.2)
      exact ((h1.sub h2).pow 2).add ((h3.sub h4).pow 2)
  exact le_of_tendsto he (Eventually.of_forall hMean)

#print axioms bernRootSq_endpoint_le
end Response.SATModel.ReverseReport


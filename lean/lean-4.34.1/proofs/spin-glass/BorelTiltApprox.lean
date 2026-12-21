module

public import FiniteField
public import Mathlib.MeasureTheory.Function.SimpleFuncDense
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section

/-!
# Finite images of probability measures on the unit ball

Approximation takes values inside the ball, including on the null set
where the original map might leave it. Compactness supplies one bound
for the two-replica test at each fixed field.
-/

namespace BorelTilt
open MeasureTheory Filter Topology
noncomputable section

variable {I : Type} [Fintype I] {Ω : Type*} [MeasurableSpace Ω]

def ball (I : Type) [Fintype I] := {x : I → ℝ | ∑ i, (x i)^2 ≤ 1}

theorem ball_zero : (0 : I → ℝ) ∈ ball I := by simp [ball]

theorem compact_ball : IsCompact (ball I) := by
  have hc : IsClosed (ball I) := isClosed_le (by fun_prop) continuous_const
  refine (isCompact_Icc (a := (-1 : I → ℝ)) (b := 1)).of_isClosed_subset hc ?_
  intro x hx
  have hh (i : I) : (x i)^2 ≤ 1 :=
    (Finset.single_le_sum (f := fun j => (x j)^2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)).trans hx
  exact ⟨fun i => show -1 ≤ x i by nlinarith [hh i],
    fun i => show x i ≤ 1 by nlinarith [hh i]⟩

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → I → ℝ}

def approx (hA : Measurable A) (n : ℕ) : SimpleFunc Ω (I → ℝ) :=
  SimpleFunc.approxOn A hA (ball I) 0 ball_zero n

theorem approx_mem (hA : Measurable A) (n : ℕ) (x : Ω) :
    approx hA n x ∈ ball I :=
  SimpleFunc.approxOn_mem hA ball_zero n x

omit [IsProbabilityMeasure μ] in
private theorem paired_mem (hb : ∀ᵐ u ∂μ, A u ∈ ball I) [SFinite μ] :
    ∀ᵐ z ∂μ.prod μ, A z.1 ∈ ball I ∧ A z.2 ∈ ball I :=
  (Measure.quasiMeasurePreserving_fst.ae hb).and (Measure.quasiMeasurePreserving_snd.ae hb)

theorem pair_integrable (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    {f : (I → ℝ) × (I → ℝ) → ℝ} (hf : Continuous f) :
    Integrable (fun z => f (A z.1, A z.2)) (μ.prod μ) := by
  obtain ⟨C,hC⟩ := (compact_ball.prod compact_ball).exists_bound_of_continuousOn hf.continuousOn
  apply (integrable_const C).mono' (hf.measurable.comp
    ((hA.comp measurable_fst).prodMk (hA.comp measurable_snd))).aestronglyMeasurable
  filter_upwards [paired_mem hb] with z hz
  exact hC _ hz

theorem pair_positive (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    {f : (I → ℝ) × (I → ℝ) → ℝ} (hf : Continuous f) (hp : ∀ x, 0 < f x) :
    0 < ∫ z, f (A z.1, A z.2) ∂μ.prod μ := by
  rw [integral_pos_iff_support_of_nonneg (fun _ => (hp _).le) (pair_integrable hA hb hf)]
  have he : Function.support (fun z : Ω × Ω => f (A z.1, A z.2)) = Set.univ :=
    Set.eq_univ_of_forall fun _ => (hp _).ne'
  rw [he, measure_univ]
  exact one_pos

theorem pair_limit (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    {f : (I → ℝ) × (I → ℝ) → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∫ z, f (approx hA n z.1, approx hA n z.2) ∂μ.prod μ)
      atTop (𝓝 (∫ z, f (A z.1, A z.2) ∂μ.prod μ)) := by
  obtain ⟨C,hC⟩ := (compact_ball.prod compact_ball).exists_bound_of_continuousOn hf.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_
    (integrable_const C) ?_ ?_
  · intro n
    have hm := (approx hA n).measurable
    exact (hf.measurable.comp
      ((hm.comp measurable_fst).prodMk (hm.comp measurable_snd))).aestronglyMeasurable
  · exact fun n => ae_of_all _ fun z => hC _ ⟨approx_mem _ _ _, approx_mem _ _ _⟩
  · filter_upwards [paired_mem hb] with z hz
    have h₁ := SimpleFunc.tendsto_approxOn hA ball_zero (subset_closure hz.1)
    have h₂ := SimpleFunc.tendsto_approxOn hA ball_zero (subset_closure hz.2)
    exact (hf.tendsto _).comp (h₁.prodMk_nhds h₂)

end
end BorelTilt

module

public import FVExteriorSeries
public import TailInvariant
@[expose] public section

/-!
# Exposing a finite family of independent couplings

We keep the entire configuration on the complement by setting the
selected entries to zero. Conditioning is implemented by an equality of
product measures, so there is no choice of conditional versions.
-/

namespace FVExterior
open MeasureTheory ProbabilityTheory Filter SpinChain
open InfiniteExterior (Ω)
open TailInvariant (coordinate)
noncomputable section

abbrev Key := ℤ × ℤ

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {I : Type} [Fintype I]

def chosen (key : I → Key) (ω : Ω) (i : I) := ω (key i)

def erase (key : I → Key) (ω : Ω) (e : Key) :=
  if e ∈ Set.range key then (0 : ℝ) else ω e

omit [Fintype I] in
theorem measurable_chosen (key : I → Key) : Measurable (chosen key) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem measurable_erase (key : I → Key) : Measurable (erase key) := by
  apply Measurable.of_eval
  intro e
  unfold erase
  split
  · exact measurable_const
  · exact measurable_pi_apply _

theorem split_indep (key : I → Key) :
    IndepFun (erase key) (chosen key) (μ ν) := by
  have he (i : Key) : coordinate i ≤ (inferInstance : MeasurableSpace Ω) :=
    (measurable_pi_apply i).comap_le
  have hi : iIndep coordinate (μ ν) :=
    (iIndepFun_infinitePi (P := fun _ : Key => ν) (X := fun _ x => x)
      (fun _ => measurable_id)).iIndep
  have hx : @Measurable Ω Ω (⨆ i ∈ (Set.range key)ᶜ, coordinate i) _ (erase key) := by
    refine @Measurable.of_eval Ω Key (fun _ => ℝ) (⨆ i ∈ (Set.range key)ᶜ, coordinate i) _ (erase key) fun i => ?_
    by_cases h : i ∈ Set.range key
    · simp only [erase, ite_eq_left h]
      exact @measurable_const ℝ Ω _ (⨆ i ∈ (Set.range key)ᶜ, coordinate i) 0
    · simp only [erase, ite_eq_right h]
      exact Measurable.of_comap_le
        (le_iSup₂ (f := fun j (_ : j ∈ (Set.range key)ᶜ) => coordinate j) i h)
  have hy : @Measurable Ω (I → ℝ) (⨆ i ∈ Set.range key, coordinate i) _ (chosen key) := by
    refine @Measurable.of_eval Ω I (fun _ => ℝ) (⨆ i ∈ Set.range key, coordinate i) _ (chosen key) fun i => ?_
    exact Measurable.of_comap_le
      (le_iSup₂ (f := fun j (_ : j ∈ Set.range key) => coordinate j) (key i)
        (Set.mem_range_self _))
  exact indep_of_indep_of_le (indep_biSup_compl he hi (Set.range key)).symm
    hx.comap_le hy.comap_le

theorem split_law (ν : Measure ℝ) [IsProbabilityMeasure ν] {key : I → Key}
    (hk : Function.Injective key) :
    (μ ν).map (fun ω => (erase key ω, chosen key ω)) =
      ((μ ν).map (erase key)).prod (Measure.pi fun _ : I => ν) := by
  have hkey : (μ ν).map (chosen key) = Measure.pi (fun _ : I => ν) := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Key => ν) hk
  rw [(split_indep key).map_prod_eq_prod_map_map (measurable_erase key).aemeasurable
    (measurable_chosen key).aemeasurable, hkey]

open ChainBoundary FiniteField Real

variable {L : ℕ}

theorem erase_prob (ν : Measure ℝ) [IsProbabilityMeasure ν] (key : I → Key) :
    IsProbabilityMeasure ((μ ν).map (erase key)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_erase key).aemeasurable).mpr inferInstance

theorem integrable_test {α : Type} [MeasurableSpace α] {m : Measure α} [IsFiniteMeasure m]
    {D : α → Draw L} (hD : Measurable D) (β σ : ℝ) (f : Spin L × Spin L → ℝ) :
    Integrable (fun x => test β σ 1 f (D x)) m := by
  have hm (x : Spin L) : Measurable (fun d => law β σ 1 d x) := by
    unfold law Covariance.law Covariance.norm Covariance.ray charge energy
    fun_prop
  refine .of_bound ?_ (∑ z, |f z|) (ae_of_all _ fun y => ?_)
  · apply Measurable.aestronglyMeasurable
    have hm' (x : Spin L) := (hm x).comp hD
    unfold test pair Covariance.mean Covariance.base
    fun_prop
  · have h := Covariance.base_nonneg (law_nonneg β σ 1 (D y)) (law_nonneg β σ 1 (D y))
    have ht := Covariance.base_total (law_total β σ 1 (D y)) (law_total β σ 1 (D y))
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum fun z _ => by
      rw [abs_mul, abs_of_nonneg (h z)]
      exact mul_le_of_le_one_left (abs_nonneg _) ((Finset.single_le_sum
        (fun w _ => h w) (Finset.mem_univ z)).trans_eq ht)

/-- Evaluate a bounded test of two replicas by integrating over the
chosen couplings first. The deterministic reconstruction only needs to
hold almost surely under the original disorder. -/
theorem split_test {key : I → Key} (hk : Function.Injective key)
    {D : Ω × (I → ℝ) → Draw L} (hD : Measurable D) (β σ : ℝ) (z : ℤ)
    (he : ∀ᵐ ω ∂μ ν, project L z σ ω = D (erase key ω, chosen key ω))
    (f : Spin L × Spin L → ℝ) :
    (∫ ω, test β σ 1 f (project L z σ ω) ∂μ ν) =
      (∫ ω, ∫ g, test β σ 1 f (D (ω,g)) ∂Measure.pi (fun _ => ν)
        ∂(μ ν).map (erase key)) ∧
    Integrable (fun ω => ∫ g, test β σ 1 f (D (ω,g)) ∂Measure.pi (fun _ => ν))
      ((μ ν).map (erase key)) := by
  let F := fun x => test β σ 1 f (D x)
  have hi : Integrable F (((μ ν).map (erase key)).prod (Measure.pi fun _ : I => ν)) :=
    integrable_test hD β σ f
  refine ⟨?_, hi.integral_prod_left⟩
  have hi' := hi
  rw [← split_law ν hk] at hi'
  refine Eq.trans (integral_congr_ae (he.mono (fun _ h => congrArg (test β σ 1 f) h))) ?_
  rw [← integral_map ((measurable_erase key).prodMk (measurable_chosen key)).aemeasurable
    hi'.aestronglyMeasurable, split_law ν hk, integral_prod F hi]

end
end FVExterior

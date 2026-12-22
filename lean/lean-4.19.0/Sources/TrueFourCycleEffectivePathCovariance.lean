module

public import TrueFourCycleEffectivePathMeeting
@[expose] public section

/-! Exact finite covariance expansion for the signed left/right path
polynomials. After disjoint probe terms cancel, only probes whose
coordinate sets meet remain. This is before averaging host paths. -/
namespace JSP960.TrueFourCycle
open MeasureTheory
open scoped BigOperators
noncomputable section

variable {X : Type*} [MeasurableSpace X]

def effectiveReadCov (μ : Measure X) (f g : X → ℝ) : ℝ :=
  (∫ x, f x*g x ∂μ) - (∫ x, f x ∂μ)*(∫ x, g x ∂μ)

theorem finite_probe_covariance_sum
    {I J : Type*} [Fintype I] [Fintype J]
    (μ : Measure X) (f : I → X → ℝ) (g : J → X → ℝ)
    (a : I → ℝ) (b : J → ℝ)
    (hf : ∀ i, Integrable (f i) μ) (hg : ∀ j, Integrable (g j) μ)
    (hfg : ∀ i j, Integrable (fun x => f i x*g j x) μ) :
    effectiveReadCov μ (fun x => ∑ i, a i*f i x) (fun x => ∑ j, b j*g j x) =
      ∑ i,∑ j, (a i*b j)*effectiveReadCov μ (f i) (g j) := by
  unfold effectiveReadCov
  have hdistrib (x : X) : (∑ i, a i*f i x)*(∑ j, b j*g j x) =
      ∑ i,∑ j, (a i*b j)*(f i x*g j x) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hmain :
      (∫ x, (∑ i, a i*f i x)*(∑ j, b j*g j x) ∂μ) =
        ∑ i, ∑ j, (a i*b j)*(∫ x, f i x*g j x ∂μ) := by
    simp_rw [hdistrib]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_finsetSum]
      · simp only [integral_const_mul]
      · intro j _
        exact (hfg i j).const_mul _
    · intro i _
      exact integrable_finsetSum _ (fun j _ => (hfg i j).const_mul _)
  rw [hmain,integral_finsetSum _ (fun i _ => (hf i).const_mul _),
    integral_finsetSum _ (fun j _ => (hg j).const_mul _)]
  simp only [integral_const_mul,mul_sub]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem effective_path_covariance_only_meeting
    (μ : Measure X) {L : ℕ}
    (f g : Fin (L+1) → X → ℝ)
    (hf : ∀ i, Integrable (f i) μ) (hg : ∀ j, Integrable (g j) μ)
    (hfg : ∀ i j, Integrable (fun x => f i x*g j x) μ)
    (hsep : ∀ i j, i.val+j.val < L → effectiveReadCov μ (f i) (g j) = 0) :
    effectiveReadCov μ (fun x => ∑ i, (-1:ℝ)^i.val*f i x)
        (fun x => ∑ j, (-1:ℝ)^j.val*g j x) =
      ∑ i,∑ j, if L ≤ i.val+j.val then
        (-1:ℝ)^(i.val+j.val)*effectiveReadCov μ (f i) (g j) else 0 := by
  rw [finite_probe_covariance_sum μ f g _ _ hf hg hfg]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_add]
  by_cases h : L ≤ i.val+j.val
  · rw [ite_eq_left h]
  · rw [ite_eq_right h,hsep i j (Nat.lt_of_not_ge h),mul_zero]

end
end JSP960.TrueFourCycle

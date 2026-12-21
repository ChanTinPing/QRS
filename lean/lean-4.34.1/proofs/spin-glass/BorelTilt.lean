module

public import BorelTiltSimple
public import FinitePositivity
public import Signed
@[expose] public section

/-!
# Signed log moment and linear positivity for arbitrary probability priors

The input map can take values outside the closed unit ball on a null set.
The Gaussian field is not coupled to the approximating measures. All
field expectations are limits under the original standard Gaussian law.
-/

namespace BorelTilt
open MeasureTheory Filter Topology Real
noncomputable section

variable {I : Type} [Fintype I] {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → I → ℝ}

theorem integrable_replicas (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    (v : ℝ) (x : I → ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun z => density μ A v x z.1 * density μ A v x z.2 *
      f (overlap (A z.1) (A z.2))) (μ.prod μ) := by
  refine ((pair_integrable hA hb (continuous_kernel v x hf)).div_const
    ((partition μ A v x)^2)).congr (ae_of_all _ fun z => ?_)
  unfold kernel density
  ring

theorem measurable_pair (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    (v : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Measurable (fun x => pair μ A v x f) := by
  apply measurable_of_tendsto_metrizable (f := fun n x => pair μ (approx hA n) v x f)
  · intro n
    simp_rw [pair_simple μ (approx hA n) (approx_mem hA n) v _ hf]
    unfold FiniteField.pair FiniteField.tilt Covariance.mean Covariance.base
      Covariance.law Covariance.norm Covariance.ray
    fun_prop
  · exact tendsto_pi_nhds.mpr (fun x => pair_tendsto hA hb v x hf)

private theorem transfer {F : ℕ → (I → ℝ) → ℝ} {G : (I → ℝ) → ℝ} {C D : ℝ}
    (hm : ∀ n, Measurable (F n)) (hb : ∀ n x, |F n x| ≤ C)
    (ht : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (G x)))
    (h : ∀ n, (∫ x, F n x ∂FiniteField.std I) ≤ D) :
    Measurable G ∧ Integrable G (FiniteField.std I) ∧
      (∫ x, G x ∂FiniteField.std I) ≤ D := by
  have hG := measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr ht)
  have hb' (n : ℕ) (x : I → ℝ) : ‖F n x‖ ≤ C := by rw [Real.norm_eq_abs]; exact hb n x
  refine ⟨hG, (integrable_const C).mono' hG.aestronglyMeasurable
    (ae_of_all _ fun x => le_of_tendsto ((ht x).norm) (Eventually.of_forall fun n => hb' n x)), ?_⟩
  have hlim := tendsto_integral_of_dominated_convergence (μ := FiniteField.std I)
    (F := F) (f := G) (fun _ => C) (fun n => (hm n).aestronglyMeasurable)
    (integrable_const C) (fun n => ae_of_all _ (hb' n)) (ae_of_all _ ht)
  exact le_of_tendsto hlim (Eventually.of_forall h)

private theorem tilt_scale {U : Type} [Fintype U] (p : U → ℝ) (B : U → I → ℝ)
    (v : ℝ) (x : I → ℝ) :
    FiniteField.tilt p B v x = FiniteField.tilt p B 1 (v • x) := by
  funext u
  simp only [FiniteField.tilt, Covariance.law, Covariance.norm, Covariance.ray,
    Finset.mul_sum, Pi.smul_apply, smul_eq_mul, one_mul, mul_assoc]

theorem signed_full (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    {v a : ℝ} (hv : 0 < v) (ha : 0 ≤ a) :
    Measurable (fun x => log (pair μ A v x (fun t => exp (-a*t)))) ∧
    Integrable (fun x => log (pair μ A v x (fun t => exp (-a*t)))) (FiniteField.std I) ∧
    (∫ x, log (pair μ A v x (fun t => exp (-a*t))) ∂FiniteField.std I) ≤ 12*a^2/v := by
  classical
  let f (t : ℝ) := exp (-a*t)
  have hf : Continuous f := by unfold f; fun_prop
  refine transfer (F := fun n x => log (pair μ (approx hA n) v x f)) (C := a)
    (fun n => (measurable_pair (approx hA n).measurable
      (ae_of_all μ (approx_mem hA n)) v hf).log) ?_ ?_ ?_
  · intro n x
    unfold f
    rw [log_simple μ _ (approx_mem hA n), tilt_scale]
    have hp := mass_nonneg μ (approx hA n)
    have ht := (mass_total μ (approx hA n)).trans_ne one_ne_zero
    have h₁ := GaussianFloor.tilt_nonneg hp Subtype.val (v • x)
    have h₂ := GaussianFloor.tilt_total hp ht Subtype.val (v • x)
    exact Covariance.free_bound h₁ h₂ h₁ h₂ _
      (LocalField.norm_q (image_ball _ (approx_mem hA n))) ha
  · intro x
    exact (pair_tendsto hA hb v x hf).log (pair_pos hA hb v x hf (fun _ => exp_pos _)).ne'
  · intro n
    unfold f
    simp_rw [log_simple μ _ (approx_mem hA n)]
    exact SignedProof.signed _ _ (mass_nonneg μ _) (mass_total μ _)
      (image_ball _ (approx_mem hA n)) hv ha

theorem positive_full (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    {v : ℝ} (hv : 0 < v) :
    Measurable (fun x => pair μ A v x (fun t => max (-t) 0)) ∧
    Integrable (fun x => pair μ A v x (fun t => max (-t) 0)) (FiniteField.std I) ∧
    (∫ x, pair μ A v x (fun t => max (-t) 0) ∂FiniteField.std I) ≤ Scales.D v := by
  classical
  let f (t : ℝ) := max (-t) 0
  have hf : Continuous f := by unfold f; fun_prop
  refine transfer (F := fun n x => pair μ (approx hA n) v x f) (C := 1)
    (fun n => measurable_pair (approx hA n).measurable (ae_of_all μ (approx_mem hA n)) v hf)
    ?_ (fun x => pair_tendsto hA hb v x hf) ?_
  · intro n x
    rw [pair_simple μ _ (approx_mem hA n) v x hf, tilt_scale]
    exact LocalField.cost_bound (mass_nonneg μ _) ((mass_total μ _).trans_ne one_ne_zero)
      (image_ball _ (approx_mem hA n)) (v • x)
  · intro n
    simp_rw [pair_simple μ _ (approx_mem hA n) v _ hf]
    exact LocalField.positive _ _ (mass_nonneg μ _) (mass_total μ _)
      (image_ball _ (approx_mem hA n)) hv

theorem signed (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    {v a : ℝ} (hv : 0 < v) (ha : 0 ≤ a) :
    (∫ x, log (pair μ A v x (fun t => exp (-a*t))) ∂FiniteField.std I) ≤ 12*a^2/v :=
  (signed_full hA hb hv ha).2.2

theorem positive (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    {v : ℝ} (hv : 0 < v) :
    (∫ x, pair μ A v x (fun t => max (-t) 0) ∂FiniteField.std I) ≤ Scales.D v :=
  (positive_full hA hb hv).2.2

end
end BorelTilt

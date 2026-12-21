module

public import QuantitativeTiltFinite
public import BorelTilt
@[expose] public section

/-! # Conditional signed moment and mean fluctuation for every center -/

namespace QuantitativeTilt
open MeasureTheory Real Filter Topology GaussianFloor SignedProof BorelTilt
open FiniteField (std)
noncomputable section

variable {I : Type} [Fintype I] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → I → ℝ}

def moment (μ : Measure Ω) (A : Ω → I → ℝ) (a : ℝ) (x : I → ℝ) :=
  log (pair μ A 1 x (fun t => exp (-a*t))) / a

theorem measurable_moment (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    (a : ℝ) : Measurable (moment μ A a) :=
  (measurable_pair hA hb 1 (f := fun t => exp (-a*t)) (by fun_prop)).log.div_const a

theorem moment_limit (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I) (a : ℝ) (x : I → ℝ) :
    Tendsto (fun n => moment μ (approx hA n) a x) atTop (𝓝 (moment μ A a x)) := by
  have hc : Continuous fun t => exp (-a*t) := by fun_prop
  exact ((pair_tendsto hA hb 1 x hc).log
    (pair_pos hA hb 1 x hc (fun _ => exp_pos _)).ne').div_const a

theorem finite_moment (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : SimpleFunc Ω (I → ℝ)) (hs : ∀ u, S u ∈ ball I) (a : ℝ) :
    moment μ S a = LocalField.moment (mass μ S) Subtype.val a := by
  funext x
  unfold moment LocalField.moment
  rw [log_simple μ _ hs]

theorem finite_moment_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : SimpleFunc Ω (I → ℝ)) (hs : ∀ u, S u ∈ ball I)
    {a : ℝ} (ha : 0 < a) (x : I → ℝ) : |moment μ S a x| ≤ 1 := by
  rw [finite_moment μ _ hs]
  exact LocalField.moment_bound (mass_nonneg μ _) ((mass_total μ _).trans_ne one_ne_zero)
    (image_ball _ hs) ha _

theorem moment_bound (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    {a : ℝ} (ha : 0 < a) (x : I → ℝ) : |moment μ A a x| ≤ 1 :=
  le_of_tendsto (moment_limit hA hb a x).abs (Eventually.of_forall fun n =>
    finite_moment_bound μ _ (approx_mem hA n) ha x)

theorem moment_mono (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    {a b : ℝ} (ha : 0 < a) (hle : a ≤ b) (x : I → ℝ) :
    moment μ A a x ≤ moment μ A b x := by
  refine le_of_tendsto_of_tendsto (moment_limit hA hb a x) (moment_limit hA hb b x)
    (Eventually.of_forall fun n => ?_)
  simp_rw [finite_moment μ _ (approx_mem hA n)]
  exact LocalField.moment_mono (mass_nonneg μ _) ((mass_total μ _).trans_ne one_ne_zero) _ _ ha hle

private theorem centered_simple (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : SimpleFunc Ω (I → ℝ)) (hs : ∀ u, S u ∈ ball I)
    (y : I → ℝ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    let F (x : I → ℝ) := moment μ S a (y + t • x)
    (∫ x, F x ∂std I) ≤ 12*a/t ∧
    (∫ x, |F x - ∫ z, F z ∂std I| ∂std I) ≤ 4*t/a := by
  classical
  have hn := (mass_total μ S).trans_ne one_ne_zero
  let B (u : S.range) := u.val
  let w := FiniteField.tilt (mass μ S) B 1 y
  let m : Model S.range I := ⟨w,B,t,tilt_nonneg (mass_nonneg μ S) B y,
    tilt_total (mass_nonneg μ S) hn B y, image_ball S hs,ht⟩
  have he (x : I → ℝ) : moment μ S a (y + t • x) = FiniteField.pressure m a x := by
    have h := split_tilt (a := fun _ => 1) (b := fun _ => t) (A := B) (B := B) (v := t)
      (mass_nonneg μ S) hn (fun _ _ => rfl) y x
    have hh : diag (fun _ => 1) y = y := by funext i; simp [diag_apply]
    have hh' : diag (fun _ => t) x = t • x := by funext i; rfl
    rw [mix_apply,hh,hh'] at h
    rw [finite_moment μ _ hs, LocalField.moment]
    change Covariance.free (FiniteField.tilt (mass μ S) B 1 (y+t • x))
      (FiniteField.tilt (mass μ S) B 1 (y+t • x)) _ a / a = _
    rw [h]
    rfl
  dsimp only
  simp_rw [he]
  refine ⟨?_,pressure_limit m ha⟩
  have hh := SignedProof.signed m.p m.A m.hp m.ht m.hA m.hv ha.le
  unfold FiniteField.pressure
  rw [integral_div]
  exact (div_le_div_of_nonneg_right hh ha.le).trans_eq
    (by change 12*a^2/t/a = 12*a/t; field_simp)

theorem centered (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    (y : I → ℝ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    let F (x : I → ℝ) := moment μ A a (y + t • x)
    (∫ x, F x ∂std I) ≤ 12*a/t ∧
    (∫ x, |F x - ∫ z, F z ∂std I| ∂std I) ≤ 4*t/a := by
  let F (n : ℕ) (x : I → ℝ) := moment μ (approx hA n) a (y + t • x)
  let G (x : I → ℝ) := moment μ A a (y + t • x)
  have h (n : ℕ) : Measurable (F n) :=
    (measurable_moment (approx hA n).measurable (ae_of_all μ (approx_mem hA n)) a).comp
      (by fun_prop : Measurable fun x => y + t • x)
  have h₁ (n : ℕ) (x : I → ℝ) : ‖F n x‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact finite_moment_bound μ _ (approx_mem hA n) ha _
  have h₂ (n : ℕ) : ‖∫ x, F n x ∂std I‖ ≤ 1 :=
    (norm_integral_le_integral_norm _).trans
      ((integral_mono (Integrable.of_bound (h n).aestronglyMeasurable 1
        (ae_of_all _ (h₁ n))).norm (integrable_const 1) (h₁ n)).trans_eq (by simp))
  have h₃ (x : I → ℝ) : Tendsto (fun n => F n x) atTop (𝓝 (G x)) :=
    moment_limit hA hb a _
  have h₄ := tendsto_integral_of_dominated_convergence (μ := std I)
    (F := F) (f := G) (fun _ => 1) (fun n => (h n).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ (h₁ n)) (ae_of_all _ h₃)
  have h₅ := tendsto_integral_of_dominated_convergence (μ := std I)
    (F := fun n x => |F n x - ∫ z, F n z ∂std I|)
    (f := fun x => |G x - ∫ z, G z ∂std I|) (fun _ => 2)
    (fun n => (continuous_abs.measurable.comp ((h n).sub measurable_const)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs]
      exact (norm_sub_le _ _).trans (by linarith [h₁ n x,h₂ n]))
    (ae_of_all _ fun x => ((h₃ x).sub h₄).abs)
  have hu (n : ℕ) := centered_simple μ _ (approx_mem hA n) y ha ht
  exact ⟨le_of_tendsto h₄ (Eventually.of_forall fun n => (hu n).1),
    le_of_tendsto h₅ (Eventually.of_forall fun n => (hu n).2)⟩

end
end QuantitativeTilt

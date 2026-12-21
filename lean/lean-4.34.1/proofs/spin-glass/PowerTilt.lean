module

public import PowerTiltFinite
public import BorelTilt
@[expose] public section

/-!
# A power law at a fixed negative threshold

We approximate the continuous upper test before passing to the event.
Atoms on the hyperplane of equality are therefore included.
-/

namespace PowerTilt
open BorelTilt MeasureTheory Filter Topology Real
open FiniteField (std)
noncomputable section

variable {I : Type} [Fintype I] {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → I → ℝ}

def event (a t : ℝ) : ℝ := if t ≤ -a then 1 else 0

theorem event_le {v a : ℝ} (t : ℝ) : event a t ≤ soft v a t := by
  unfold event soft
  split_ifs with h
  · rw [max_eq_right (by linarith : t+a ≤ 0), mul_zero, exp_zero]
  · exact (exp_pos _).le

theorem event_meas (a : ℝ) : Measurable (event a) :=
  measurable_const.ite (measurableSet_le measurable_id measurable_const) measurable_const

theorem pair_event_meas (hA : Measurable A) (v a : ℝ) :
    Measurable (fun x => pair μ A v x (event a)) := by
  have hm : Measurable (fun z : (I → ℝ) × (Ω × Ω) =>
      kernel v z.1 (event a) (A z.2.1, A z.2.2)) := by
    have := event_meas a
    unfold kernel weight overlap
    fun_prop
  have hd : Measurable (fun z : (I → ℝ) × Ω => weight v z.1 (A z.2)) := by
    unfold weight; fun_prop
  have hp : Measurable (partition μ A v) :=
    hd.stronglyMeasurable.integral_prod_right'.measurable
  simp_rw [pair_ratio]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable.div (hp.pow_const 2)

theorem event_range (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    (v a : ℝ) (x : I → ℝ) :
    pair μ A v x (event a) ∈ Set.Icc (0:ℝ) (pair μ A v x (soft v a)) := by
  let w (z : Ω × Ω) := density μ A v x z.1 * density μ A v x z.2
  have hd (u : Ω) : 0 ≤ density μ A v x u :=
    div_nonneg (exp_pos _).le (partition_pos hA hb v x).le
  have hw (z : Ω × Ω) : 0 ≤ w z := mul_nonneg (hd _) (hd _)
  have hi := integrable_replicas hA hb v x (soft_cont v a)
  let F (z : Ω × Ω) := w z * event a (overlap (A z.1) (A z.2))
  have hp (z : Ω × Ω) : 0 ≤ F z :=
    mul_nonneg (hw z) (by unfold event; split <;> norm_num)
  have hm : Measurable F := by
    have := event_meas a
    unfold F w density weight overlap
    fun_prop
  have hu (z : Ω × Ω) : F z ≤ w z * soft v a (overlap (A z.1) (A z.2)) :=
    mul_le_mul_of_nonneg_left (event_le _) (hw _)
  have hF := hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hp z)]; exact hu z)
  exact ⟨integral_nonneg hp, integral_mono hF hi hu⟩

theorem soft_power (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    {v a : ℝ} (hv : 1 ≤ v) (ha : 0 < a) (ha' : a ≤ 1) :
    (∀ x, pair μ A v x (soft v a) ∈ Set.Icc (0:ℝ) 1) ∧
    (∫ x, pair μ A v x (soft v a) ∂std I) ≤ 20 * v ^ (-(a^2/1920)) := by
  classical
  let S := approx hA
  let M (n : ℕ) : SignedProof.Model (S n).range I :=
    ⟨BorelTilt.mass μ (S n), Subtype.val, v, mass_nonneg μ (S n), mass_total μ (S n),
      image_ball _ (approx_mem hA n), by linarith⟩
  let F (n : ℕ) (x : I → ℝ) := mass (M n) a x
  have he (n : ℕ) (x : I → ℝ) : F n x = pair μ (S n) v x (soft v a) :=
    (pair_simple μ _ (approx_mem hA n) v x (soft_cont v a)).symm
  have hm (n : ℕ) : Measurable (F n) := by
    rw [show F n = _ from funext (he n)]
    exact measurable_pair (S n).measurable (ae_of_all μ (approx_mem hA n)) v (soft_cont v a)
  have ht (x : I → ℝ) : Tendsto (fun n => F n x) atTop (𝓝 (pair μ A v x (soft v a))) := by
    simp_rw [he]
    exact pair_tendsto hA hb v x (soft_cont v a)
  constructor
  · exact fun x => ⟨(pair_pos hA hb v x (soft_cont v a) (fun _ => exp_pos _)).le,
      le_of_tendsto (ht x) (Eventually.of_forall fun n => (mass_range (M n) a ha' x).2)⟩
  · have h := tendsto_integral_of_dominated_convergence (F := F)
      (f := fun x => pair μ A v x (soft v a)) (μ := std I) (fun _ => 1)
      (fun n => (hm n).aestronglyMeasurable) (integrable_const 1)
      (fun n => ae_of_all _ fun x => by
        have hr := mass_range (M n) a ha' x
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨(by linarith [exp_pos (-2*(M n).v),hr.1] : -1 ≤ mass (M n) a x),hr.2⟩)
      (ae_of_all _ ht)
    exact le_of_tendsto h (Eventually.of_forall fun n => finite_power (M n) ha ha' hv)

theorem power_full (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    {v a : ℝ} (hv : 1 ≤ v) (ha : 0 < a) (ha' : a ≤ 1) :
    Measurable (fun x => pair μ A v x (event a)) ∧
    Integrable (fun x => pair μ A v x (event a)) (std I) ∧
    (∫ x, pair μ A v x (event a) ∂std I) ≤ 20 * v ^ (-(a^2/1920)) := by
  obtain ⟨hu,h⟩ := soft_power hA hb hv ha ha'
  have hm := pair_event_meas (μ := μ) hA v a
  have he := event_range hA hb v a
  have hi : Integrable (fun x => pair μ A v x (soft v a)) (std I) :=
    Integrable.of_bound (measurable_pair hA hb v (soft_cont v a)).aestronglyMeasurable 1
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hu x).1]; exact (hu x).2)
  have hj := hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (he x).1]; exact (he x).2)
  exact ⟨hm,hj,(integral_mono hj hi (fun x => (he x).2)).trans h⟩

theorem power (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    {v a : ℝ} (hv : 1 ≤ v) (ha : 0 < a) (ha' : a ≤ 1) :
    (∫ x, pair μ A v x (fun t => if t ≤ -a then 1 else 0) ∂std I) ≤
      20 * v ^ (-(a^2/1920)) :=
  (power_full hA hb hv ha ha').2.2

end
end PowerTilt

module

public import Response.SATSign.MellinMajorant
public import Response.SATSign.IteratedDifference
public import Response.SAT.Branch
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
@[expose] public section

namespace Response.SATSign
open MeasureTheory Filter Set
open Response.ER (Law UnitInterval)

noncomputable def mellinKernel (k : ℕ) (s : ℝ) (x : UnitInterval) : ℝ :=
  x.val^s * (Real.log x.val)^k

noncomputable def mellinDerivative (ρ : Law) (k : ℕ) (s : ℝ) : ℝ :=
  ∫ x, mellinKernel k s x ∂ρ.toMeasure

theorem mellinKernel_meas (k : ℕ) (s : ℝ) : Measurable (mellinKernel k s) := by
  unfold mellinKernel
  fun_prop

theorem mellinKernel_abs_le {k : ℕ} {s b : ℝ} (hk : 0<k) (hb : 0≤b) (hs : b<s) (x : UnitInterval) :
    |mellinKernel k s x| ≤ x.val^b * (((k:ℝ)/(s-b))*Real.exp (-1))^k := by
  unfold mellinKernel
  rw [abs_mul,abs_pow,abs_of_nonneg (Real.rpow_nonneg x.property.1 _)]
  exact mellin_point_bound x.property.1 x.property.2 hb hs hk

theorem mellinKernel_int (ρ : Law) (k : ℕ) {s : ℝ} (hs : 0<s) :
    Integrable (mellinKernel k s) ρ.toMeasure := by
  cases eq_zero_or_pos k with
  | inl h =>
    subst k
    apply (integrable_const (1:ℝ)).mono' (mellinKernel_meas _ _).aestronglyMeasurable
    filter_upwards with x
    simp only [mellinKernel,pow_zero,mul_one,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg x.property.1 _)]
    exact Real.rpow_le_one x.property.1 x.property.2 hs.le
  | inr hk =>
    apply (integrable_const ((((k:ℝ)/s)*Real.exp (-1))^k)).mono' (mellinKernel_meas _ _).aestronglyMeasurable
    filter_upwards with x
    simpa only [Real.norm_eq_abs,Real.rpow_zero,sub_zero,one_mul] using mellinKernel_abs_le hk le_rfl hs x

theorem mellinKernel_step (k : ℕ) (x : UnitInterval) {s : ℝ} (hs : 0<s) :
    HasDerivAt (fun t => mellinKernel k t x) (mellinKernel (k+1) s x) s := by
  rcases x.property.1.eq_or_lt with h|h
  · have he : (fun t => mellinKernel k t x) =ᶠ[nhds s] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      have h0 : t ≠ 0 := (show 0<t from ht).ne'
      simp [mellinKernel,← h,Real.zero_rpow h0]
    apply he.hasDerivAt_iff.mpr
    have heq : mellinKernel (k+1) s x = 0 := by simp [mellinKernel,← h,Real.zero_rpow hs.ne']
    rw [heq]
    exact hasDerivAt_const _ _
  · have h1 := (hasDerivAt_id s).const_rpow h
    have h2 := h1.mul_const ((Real.log x.val)^k)
    convert h2 using 1
    · rfl
    · simp only [mellinKernel,pow_succ,id_eq]
      ring

theorem mellin_step (ρ : Law) (k : ℕ) {s : ℝ} (hs : 0<s) :
    HasDerivAt (mellinDerivative ρ k) (mellinDerivative ρ (k+1) s) s := by
  let B := (((k+1:ℕ):ℝ)/(s/2)*Real.exp (-1))^(k+1)
  have hdiff (x : UnitInterval) (t : ℝ) (ht : t ∈ Ioi (s/2)) :
      HasDerivAt (fun u => mellinKernel k u x) (mellinKernel (k+1) t x) t :=
    mellinKernel_step k x (lt_trans (half_pos hs) (mem_Ioi.mp ht))
  have hB (x : UnitInterval) (t : ℝ) (ht : t ∈ Ioi (s/2)) :
      ‖mellinKernel (k+1) t x‖ ≤ B := by
    have ht' : 0 < t := lt_trans (half_pos hs) (mem_Ioi.mp ht)
    have hh := mellinKernel_abs_le (show 0<k+1 by omega) (show (0:ℝ)≤0 by rfl) ht' x
    simp only [Real.rpow_zero,one_mul,sub_zero] at hh
    rw [Real.norm_eq_abs]
    apply hh.trans
    unfold B
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity) (mem_Ioi.mp ht).le)
      (Real.exp_pos _).le
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => mellinKernel k t x) (F' := fun t x => mellinKernel (k+1) t x)
    (μ := ρ.toMeasure) (s := Ioi (s/2)) (bound := fun _ => B)
    (Ioi_mem_nhds (by linarith : s/2<s))
    (Eventually.of_forall fun t => (mellinKernel_meas _ _).aestronglyMeasurable)
    (mellinKernel_int ρ k hs) ((mellinKernel_meas _ _).aestronglyMeasurable)
    (Eventually.of_forall hB) (integrable_const _) (Eventually.of_forall hdiff)
  exact hh.2

theorem iterate_deriv_mellin (ρ : Law) (n : ℕ) :
    EqOn ((deriv^[n]) (mellinDerivative ρ 0)) (mellinDerivative ρ n) (Ioi 0) := by
  induction n with
  | zero => intro s _; rfl
  | succ n ih =>
    intro s hs
    have he : ((deriv^[n]) (mellinDerivative ρ 0)) =ᶠ[nhds s] mellinDerivative ρ n := by
      filter_upwards [Ioi_mem_nhds (mem_Ioi.mp hs)] with y hy
      exact ih hy
    simp only [Function.iterate_succ_apply']
    rw [he.deriv_eq]
    exact (mellin_step ρ n hs).deriv

theorem mellin_derivative_bound (ρ : Law) {k : ℕ} (hk : 0<k) {b s : ℝ}
    (hb : 0≤b) (hs : b<s) :
    |((deriv^[k]) (mellinDerivative ρ 0)) s| ≤
      (mellinDerivative ρ 0 b)*(((k:ℝ)/(s-b))*Real.exp (-1))^k := by
  have he := iterate_deriv_mellin ρ k (show s ∈ Ioi (0:ℝ) from hb.trans_lt hs)
  rw [he,← Real.norm_eq_abs]
  unfold mellinDerivative
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_mul_const]
  have hI : Integrable (fun x => mellinKernel 0 b x * (((k:ℝ)/(s-b))*Real.exp (-1))^k) ρ.toMeasure := by
    by_cases hz : b=0
    · simpa [hz,mellinKernel] using
        (integrable_const ((((k:ℝ)/s)*Real.exp (-1))^k) (μ := ρ.toMeasure))
    · exact (mellinKernel_int ρ 0 (lt_of_le_of_ne hb (Ne.symm hz))).mul_const _
  apply integral_mono (mellinKernel_int ρ k (hb.trans_lt hs)).norm hI
  intro p
  simpa [Real.norm_eq_abs,mellinKernel] using mellinKernel_abs_le hk hb hs p

end Response.SATSign

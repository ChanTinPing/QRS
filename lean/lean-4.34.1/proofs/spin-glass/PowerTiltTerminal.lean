module

public import PowerTiltRate
@[expose] public section

/-!
# Terminal smoothing and the abstract power law

At the final correlation the conditional radius is 1/v. The normalized
pressure becomes 4-Lipschitz in the independent standard Gaussian field.
A first absolute moment suffices for the rational barrier.
-/

namespace PowerTilt.Smooth
open MeasureTheory Filter Topology Real GaussianPairLaw SignedProof
open FiniteField (std)
noncomputable section

variable {I : Type} [Fintype I] (m : Smooth I)

def tail (v : ℝ) (x : Space I) := exp (-(4*v*m.g x))

theorem tail_bound {v : ℝ} (hv : 0 < v) (x : Space I) : ‖m.tail v x‖ ≤ 1 := by
  rw [tail, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) (m.range _).1))

theorem tail_meas (v : ℝ) : Measurable (m.tail v) := by
  have hc := m.cont
  unfold tail
  fun_prop

theorem terminal_moment [DecidableEq I] {r v : ℝ} (hv : 0 < v) (he : √(1-r^2) = v⁻¹)
    (x : Space I) :
    (∫ y, |4*v*m.g (param r (x,y)).2 - 4*m.Z r x| ∂std I) ≤ 8 := by
  let Y (y : Space I) := (param r (x,y)).2
  let X (y : Space I) := 4*v*m.g (Y y)
  let d (y : Space I) (i : I) := 4*m.d (Y y) i
  have hi : Integrable X (std I) := (m.mean_int r x).const_mul _
  have hd : Continuous d := by have := m.dcont; unfold d Y param; fun_prop
  have hX (p : ℝ → Space I) (t : ℝ) (q : Space I)
      (hq : ∀ i, HasDerivAt (fun s => p s i) (q i) t) :
      HasDerivAt (fun s => X (p s)) (∑ i, d (p t) i * q i) t := by
    have hy (i : I) : HasDerivAt (fun s => Y (p s) i) (√(1-r^2) * q i) t :=
      ((hq i).const_mul _).const_add (r*x i)
    refine ((m.diff (fun s => Y (p s)) t (fun i => √(1-r^2)*q i) hy).const_mul
      (4*v)).congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he]
    unfold d
    field_simp
  have hu (y : Space I) : ∑ i, (d y i)^2 ≤ (4:ℝ)^2 := by
    unfold d
    simp only [mul_pow, ← Finset.mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) (m.unit _)
  have hmean : (∫ y, X y ∂std I) = 4*m.Z r x := by
    unfold X Z scale mean Y
    rw [integral_const_mul, he, inv_inv, mul_assoc]
  have h := FiniteField.gaussian_fluctuation X d hi hd hX (by norm_num) hu
  rw [hmean] at h
  exact h.trans (by norm_num)

theorem terminal_bound [DecidableEq I] {r v : ℝ} (hv : 0 < v) (he : √(1-r^2) = v⁻¹)
    (x : Space I) :
    (∫ y, m.tail v (param r (x,y)).2 ∂std I) ≤ 20 * f (m.Z r x) := by
  let z := m.Z r x
  have hz : 0 ≤ z := m.Z_nonneg _ _
  have hm : Integrable (fun y => m.tail v (param r (x,y)).2) (std I) := by
    have ht := m.cont
    exact Integrable.of_bound (by unfold tail param; fun_prop) 1
      (ae_of_all _ fun y => m.tail_bound hv _)
  rcases le_total z 1 with h | h
  · have hs := integral_mono hm (integrable_const 1) (fun y => by
      simpa only [Real.norm_eq_abs, abs_of_pos (exp_pos _), tail] using
        m.tail_bound hv (param r (x,y)).2)
    rw [integral_const, probReal_univ, one_smul] at hs
    have hb := (div_le_iff₀ (by positivity : 0 < z+3)).mp (f_lower hz)
    exact hs.trans (by nlinarith [(f_range hz).1])
  · have hz' : 0 < z := by linarith
    have hi : Integrable (fun y => |4*v*m.g (param r (x,y)).2 - 4*z|) (std I) :=
      (((m.mean_int r x).const_mul _).sub (integrable_const _)).abs
    have hs := integral_mono hm (((integrable_const 1).add hi).div_const z)
      (fun y => terminal h (mul_nonneg (by positivity) (m.range _).1))
    change _ ≤ ∫ y, (1+|4*v*m.g (param r (x,y)).2 - 4*z|) / z ∂std I at hs
    rw [integral_div, integral_add (integrable_const _) hi, integral_const, probReal_univ,
      one_smul] at hs
    refine hs.trans ((div_le_div_of_nonneg_right (add_le_add le_rfl
      (m.terminal_moment hv he x)) hz'.le).trans ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (f_lower hz) (by norm_num : (0:ℝ) ≤ 20))
    change ((1:ℝ)+8)/z ≤ 20*(3/(z+3))
    field_simp
    linarith

theorem terminal_integral [DecidableEq I] {r v : ℝ} (hr : r ∈ Set.Ico (0:ℝ) 1)
    (hv : 0 < v) (he : √(1-r^2) = v⁻¹) :
    (∫ x, m.tail v x ∂std I) ≤ 20 * m.H r := by
  have h : MeasurePreserving (fun z : Pair I => (param r z).2) (standard I) (std I) :=
    (show MeasurePreserving Prod.snd (law (I := I) r) (std I) from
      ⟨measurable_snd, snd_law (Set.Ico_subset_Icc_self hr)⟩).comp (param_law r)
  have hi : Integrable (m.tail v) (std I) :=
    Integrable.of_bound (m.tail_meas v).aestronglyMeasurable 1
      (ae_of_all _ (m.tail_bound hv))
  have hp : Integrable (fun z : Pair I => m.tail v (param r z).2) (standard I) :=
    h.integrable_comp_of_integrable hi
  have ht := integral_map h.measurable.aemeasurable (f := m.tail v)
    (by rw [h.map_eq]; exact hi.aestronglyMeasurable)
  rw [h.map_eq] at ht
  rw [ht, integral_prod _ hp, H, ← integral_const_mul]
  exact integral_mono hp.integral_prod_left ((m.f_int r).const_mul _) (m.terminal_bound hv he)

theorem power [DecidableEq I] {v c : ℝ} (hv : 1 ≤ v) (hc : 0 ≤ c) (hc' : c ≤ 1/2)
    (hl : ∀ r ∈ Set.Ioo (0:ℝ) 1, ∀ x, c ≤ m.Z r x) :
    (∫ x, m.tail v x ∂std I) ≤ 20 * v ^ (-(c/10)) := by
  have hp : 0 < v := by linarith
  have hu : v⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv
  let r := √(1 - (v⁻¹)^2)
  have hr : r ∈ Set.Ico (0:ℝ) 1 :=
    ⟨sqrt_nonneg _, (sqrt_lt' (by norm_num)).mpr (by nlinarith [sq_pos_of_pos (inv_pos.mpr hp)])⟩
  have he : √(1-r^2) = v⁻¹ := by
    rw [show r^2 = 1-(v⁻¹)^2 from sq_sqrt (by nlinarith [inv_pos.mpr hp]),
      sub_sub_cancel, sqrt_sq (inv_pos.mpr hp).le]
  have hh := m.H_power hr hc hc' (fun t ht => hl t ⟨ht.1,ht.2.trans hr.2⟩)
  rw [scale, he, inv_inv] at hh
  exact (m.terminal_integral hr hp he).trans (mul_le_mul_of_nonneg_left hh (by norm_num))

end
end PowerTilt.Smooth

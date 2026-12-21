module

public import SignedCorrelation
public import GaussianFluctuation
@[expose] public section

/-!
# Gaussian averages of a bounded function with bounded gradient

For correlation r, the field with an independent conditional Gaussian
component is the second coordinate of GaussianPairLaw.param.
-/

namespace PowerTilt
open MeasureTheory Filter Topology Real GaussianPairLaw SignedProof
open FiniteField (std)
noncomputable section

structure Smooth (I : Type) [Fintype I] where
  g : Space I → ℝ
  d : Space I → I → ℝ
  cont : Continuous g
  dcont : Continuous d
  range : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1
  unit : ∀ x, ∑ i, (d x i)^2 ≤ 1
  diff : ∀ (x : ℝ → Space I) (t : ℝ) (y : Space I),
    (∀ i, HasDerivAt (fun s => x s i) (y i) t) →
      HasDerivAt (fun s => g (x s)) (∑ i, d (x t) i * y i) t

def scale (r : ℝ) := (√(1-r^2))⁻¹

theorem scale_pos {r : ℝ} (h : r ∈ Set.Ico (0 : ℝ) 1) : 0 < scale r :=
  inv_pos.mpr (sqrt_pos.mpr (by nlinarith [h.1,h.2]))

theorem scale_deriv {r : ℝ} (h : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt scale (r * scale r ^ 3) r := by
  have hz := noise_pos h
  refine ((((hasDerivAt_pow 2 r).const_sub (1:ℝ)).sqrt hz.ne').inv
    (sqrt_pos.mpr hz).ne').congr_deriv ?_
  unfold scale
  norm_num
  ring

namespace Smooth

variable {I : Type} [Fintype I] (m : Smooth I)

def mean (r : ℝ) (x : Space I) := ∫ y, m.g (param r (x,y)).2 ∂std I
def Z (r : ℝ) (x : Space I) := scale r * m.mean r x
def D (r : ℝ) (x : Space I) (i : I) := ∫ y, m.d (param r (x,y)).2 i ∂std I
def L (r : ℝ) (z : Pair I) := ∑ i, m.d (param r z).2 i * speed r z i
def T (r : ℝ) (x : Space I) := ∫ y, m.L r (x,y) ∂std I

theorem coord (x : Space I) (i : I) : |m.d x i| ≤ 1 := by
  have h := (Finset.single_le_sum (f := fun j => (m.d x j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans (m.unit x)
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem mean_int (r : ℝ) (x : Space I) :
    Integrable (fun y => m.g (param r (x,y)).2) (std I) := by
  have hc := m.cont
  apply Integrable.of_bound (by unfold param; fun_prop) 1
  exact ae_of_all _ fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (m.range _).1]
    exact (m.range _).2

theorem D_int (r : ℝ) (x : Space I) (i : I) :
    Integrable (fun y => m.d (param r (x,y)).2 i) (std I) := by
  have hc := m.dcont
  apply Integrable.of_bound (by unfold param; fun_prop) 1
  exact ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact m.coord _ _

theorem mean_range (r : ℝ) (x : Space I) : m.mean r x ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨integral_nonneg fun _ => (m.range _).1,
    (integral_mono (m.mean_int r x) (integrable_const 1) (fun _ => (m.range _).2)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])⟩

theorem Z_nonneg (r : ℝ) (x : Space I) : 0 ≤ m.Z r x :=
  mul_nonneg (by unfold scale; positivity) (m.mean_range r x).1

theorem Z_bound (r : ℝ) (x : Space I) : m.Z r x ≤ scale r :=
  mul_le_of_le_one_right (by unfold scale; positivity) (m.mean_range r x).2

theorem D_bound (r : ℝ) (x : Space I) (i : I) : |m.D r x i| ≤ 1 := by
  exact (abs_integral_le_integral_abs).trans
    ((integral_mono (m.D_int r x i).abs (integrable_const 1) (fun _ => m.coord _ _)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul]))

theorem Z_meas (r : ℝ) : Measurable (m.Z r) := by
  have hc := m.cont
  have hm : Measurable (fun z : Pair I => m.g (param r z).2) := by unfold param; fun_prop
  exact measurable_const.mul (hm.stronglyMeasurable.integral_prod_right' (ν := std I)).measurable

theorem D_meas (r : ℝ) (i : I) : Measurable (fun x => m.D r x i) := by
  have hc := m.dcont
  have hm : Measurable (fun z : Pair I => m.d (param r z).2 i) := by unfold param; fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem L_meas (r : ℝ) : Measurable (m.L r) := by
  have hc := m.dcont
  unfold L param speed
  fun_prop

theorem T_meas (r : ℝ) : Measurable (m.T r) := (m.L_meas r).stronglyMeasurable.integral_prod_right'.measurable

theorem D_dot (r : ℝ) (x y : Space I) : ∑ i, m.D r x i * m.d y i ≤ 1 := by
  have hh (i : I) := (m.D_int r x i).mul_const (m.d y i)
  unfold D
  simp_rw [← integral_mul_const]
  rw [← integral_finsetSum _ (fun i _ => hh i)]
  refine (integral_mono (integrable_finsetSum _ (fun i _ => hh i))
    (integrable_const 1) (fun z => ?_)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  let u := (param r (x,z)).2
  have h : ∑ i, m.d u i * m.d y i ≤ ∑ i, ((m.d u i)^2 + (m.d y i)^2)/2 :=
    Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (m.d u i - m.d y i)]
  rw [← Finset.sum_div, Finset.sum_add_distrib] at h
  exact h.trans (by linarith [m.unit u,m.unit y])

theorem L_bound {r C : ℝ} (hh : |r / √(1-r^2)| ≤ C) (z : Pair I) :
    ‖m.L r z‖ ≤ envelope C (1/3) z := by
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, show (1:ℝ)/3 * 3 = 1 by norm_num, mul_one]
  refine (mul_le_of_le_one_left (abs_nonneg _) (m.coord _ i)).trans ?_
  unfold speed
  exact (abs_sub _ _).trans (add_le_add le_rfl
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right hh (abs_nonneg _))))

theorem L_int (r : ℝ) : Integrable (m.L r) (standard I) :=
  (env_int |r / √(1-r^2)| (1/3)).mono' (m.L_meas r).aestronglyMeasurable
    (ae_of_all _ (m.L_bound le_rfl))

omit [Fintype I] in
theorem update_curve [DecidableEq I] (x : Space I) (i j : I) (t : ℝ) :
    HasDerivAt (fun s => Function.update x i s j) (if j=i then 1 else 0) t := by
  by_cases h : j = i
  · simp [h, hasDerivAt_id']
  · simp [h, hasDerivAt_const]

theorem Z_deriv [DecidableEq I] (r : ℝ) (x : Space I) (i : I) (t : ℝ) :
    HasDerivAt (fun s => m.Z r (Function.update x i s))
      (scale r * (r * m.D r (Function.update x i t) i)) t := by
  let F (s : ℝ) (y : Space I) := m.g (param r (Function.update x i s,y)).2
  let G (s : ℝ) (y : Space I) := r * m.d (param r (Function.update x i s,y)).2 i
  have hd (s : ℝ) (y : Space I) : HasDerivAt (fun a => F a y) (G s y) s := by
    refine (m.diff (fun a => (param r (Function.update x i a,y)).2) s
      (fun j => r * (if j=i then 1 else 0)) (fun j =>
      ((update_curve x i j s).const_mul r).add_const (√(1-r^2)*y j))).congr_deriv ?_
    simp [G,mul_comm]
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (μ := std I) (x₀ := t) (s := Set.univ) (bound := fun _ => |r|) univ_mem
    (Eventually.of_forall fun s => (m.mean_int r (Function.update x i s)).aestronglyMeasurable)
    (m.mean_int r (Function.update x i t))
    ((m.D_int r (Function.update x i t) i).const_mul r).aestronglyMeasurable
    (ae_of_all _ fun y a _ => by
      unfold G
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (m.coord _ i))
    (integrable_const _) (ae_of_all _ fun y a _ => hd a y)).2
  unfold G at h
  rw [integral_const_mul] at h
  exact h.const_mul _

theorem envelope_int (C : ℝ) (x : Space I) :
    Integrable (fun y => envelope C (1/3) (x,y)) (std I) :=
  integrable_finsetSum _ fun i _ =>
    ((integrable_const |x i|).add ((coord_int i).abs.const_mul C)).mul_const _

theorem T_bound {r C : ℝ} (hh : |r / √(1-r^2)| ≤ C) (x : Space I) :
    |m.T r x| ≤ ∫ y, envelope C (1/3) (x,y) ∂std I := by
  have h : AEStronglyMeasurable (fun y => m.L r (x,y)) (std I) :=
    ((m.L_meas r).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hi := (envelope_int C x).mono' h (ae_of_all _ fun y => m.L_bound hh (x,y))
  exact abs_integral_le_integral_abs.trans (integral_mono hi.abs (envelope_int C x)
    (fun y => by simpa only [Real.norm_eq_abs] using m.L_bound hh (x,y)))

theorem mean_deriv {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) (x : Space I) :
    HasDerivAt (fun t => m.mean t x) (m.T r x) r := by
  let b := fun t : ℝ => |t / √(1 - t ^ 2)|
  let C := b r + 1
  have hc : ContinuousAt b r :=
    ((continuousAt_id.div ((continuousAt_const.sub (continuousAt_id.pow 2)).sqrt)
      (Real.sqrt_pos.mpr (noise_pos hr)).ne')).abs
  have hS : {t | t ∈ Set.Ioo (0:ℝ) 1 ∧ b t < C} ∈ 𝓝 r :=
    Filter.inter_mem (Ioo_mem_nhds hr.1 hr.2)
      (hc.eventually (gt_mem_nhds (show b r < C from lt_add_one _)))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => m.g (param s (x,y)).2) (F' := fun s y => m.L s (x,y))
    (bound := fun y => envelope C (1/3) (x,y)) hS
    (Eventually.of_forall fun s => (m.mean_int s x).aestronglyMeasurable)
    (m.mean_int r x) ((m.L_meas r).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun y _ ht => m.L_bound ht.2.le (x,y)) (envelope_int C x)
    (ae_of_all _ fun y t ht => m.diff (fun a => (param a (x,y)).2) t (speed t (x,y))
      (param_diff ht.1 (x,y)))).2

end Smooth
end
end PowerTilt

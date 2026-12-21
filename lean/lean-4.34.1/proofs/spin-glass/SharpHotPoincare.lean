module

public import PowerTiltSmooth
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
@[expose] public section

/-!
# Gaussian Poincaré inequality with constant one

Differentiate the mixed second moment at correlation r. The conditional
Stein identity removes the velocity denominator. The two gradient energies
then have identical marginals.
-/

namespace SharpHot
open MeasureTheory Filter Topology Real GaussianPairLaw SignedProof
open FiniteField (std)
open PowerTilt
noncomputable section

variable {I : Type} [Fintype I] (m : Smooth I)

def F (r : ℝ) := ∫ z, m.g z.1 * m.g z.2 ∂law r
def Q (r : ℝ) (z : Pair I) := m.g z.1 * m.g (param r z).2
def R (r : ℝ) (z : Pair I) := m.L r z * m.g z.1

theorem g_bound (x : Space I) : |m.g x| ≤ 1 :=
  by rw [abs_of_nonneg (m.range _).1]; exact (m.range _).2

theorem F_cont : Continuous (F m) := by
  have hc := m.cont
  refine continuous_law (K := 1) (by fun_prop) ?_
  intro z
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (g_bound m _)).trans (g_bound m _)

theorem F_param (r : ℝ) : F m r = ∫ z, Q m r z ∂standard I := by
  have hc := m.cont
  exact integral_param r (f := fun z => m.g z.1 * m.g z.2) (by fun_prop)

theorem F_zero : F m 0 = (∫ x, m.g x ∂std I)^2 := by
  rw [F_param]
  simp only [Q, param, zero_smul, zero_pow (by decide : 2 ≠ 0), sub_zero,
    sqrt_one, one_smul, zero_add]
  rw [integral_prod_mul, sq]
  rfl

theorem F_one : F m 1 = ∫ x, m.g x ^ 2 ∂std I := by
  rw [F_param]
  simp only [Q, param, one_smul, one_pow, sub_self, sqrt_zero, zero_smul, add_zero, ← sq]
  rw [integral_fun_fst (fun x => m.g x ^ 2), probReal_univ, one_smul]
  rfl

theorem F_deriv {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (F m) (∫ z, R m r z ∂standard I) r := by
  let b := fun t : ℝ => |t / √(1 - t ^ 2)|
  let C := b r + 1
  have hc : ContinuousAt b r :=
    ((continuousAt_id.div ((continuousAt_const.sub (continuousAt_id.pow 2)).sqrt)
      (Real.sqrt_pos.mpr (noise_pos hr)).ne')).abs
  have hS : {t | t ∈ Set.Ioo (0:ℝ) 1 ∧ b t < C} ∈ 𝓝 r :=
    Filter.inter_mem (Ioo_mem_nhds hr.1 hr.2)
      (hc.eventually (gt_mem_nhds (show b r < C from lt_add_one _)))
  have hg := m.cont
  have hQ (t : ℝ) : Measurable (Q m t) := by unfold Q param; fun_prop
  have hi : Integrable (Q m r) (standard I) := by
    apply Integrable.of_bound (hQ r).aestronglyMeasurable 1
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs, Q, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (g_bound m _)).trans (g_bound m _)
  have hR : Measurable (R m r) := (m.L_meas r).mul (m.cont.measurable.comp measurable_fst)
  rw [show F m = fun t => ∫ z, Q m t z ∂standard I from funext (F_param m)]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := Q m) (F' := R m) (bound := envelope C (1/3)) hS
    (Eventually.of_forall fun t => (hQ t).aestronglyMeasurable) hi
    hR.aestronglyMeasurable ?_ (env_int C (1/3)) ?_).2
  · refine ae_of_all _ fun z t ht => ?_
    rw [R, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (by
      rw [Real.norm_eq_abs]; exact g_bound m _)).trans (m.L_bound ht.2.le z)
  · refine ae_of_all _ fun z t ht => ?_
    exact ((m.diff (fun s => (param s z).2) t (speed t z) (param_diff ht.1 z)).const_mul
      (m.g z.1)).congr_deriv (mul_comm _ _)

def pay (i : I) (z : Pair I) := m.g z.1 * m.d z.2 i
def grad (i : I) (z : Pair I) := m.d z.1 i * m.d z.2 i

theorem pay_bound (i : I) (z : Pair I) : ‖pay m i z‖ ≤ 1 := by
  rw [pay, Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (m.coord _ _)).trans (g_bound m _)

theorem pay_meas (i : I) : Measurable (pay m i) := by
  have := m.cont
  have := m.dcont
  unfold pay
  fun_prop

theorem pay_resid {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) (i : I) :
    Integrable (fun z => Model.resid r i z * pay m i z) (law r) :=
  (Model.resid_int hr i).mul_bdd (pay_meas m i).aestronglyMeasurable
    (c := 1) (ae_of_all _ (pay_bound m i))

theorem grad_int (r : ℝ) (i : I) : Integrable (grad m i) (law r) := by
  have hm := m.dcont
  refine Integrable.of_bound (by unfold grad; fun_prop) 1 (ae_of_all _ fun z => ?_)
  rw [grad, Real.norm_eq_abs, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (m.coord _ _)).trans (m.coord _ _)

theorem ibp [DecidableEq I] {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) (i : I) :
    (∫ z, Model.resid r i z * pay m i z ∂law r) =
      (1-r^2) * ∫ z, grad m i z ∂law r := by
  refine ibp_left hr i (pay m i) (grad m i) ?_
    (Integrable.of_bound (pay_meas m i).aestronglyMeasurable 1 (ae_of_all _ (pay_bound m i)))
    (grad_int m r i) (pay_resid m hr i)
  intro y x t
  refine ((m.diff (fun s => Function.update x i s) t (fun j => if j=i then 1 else 0)
    (fun j => Smooth.update_curve x i j t)).mul_const (m.d y i)).congr_deriv ?_
  simp [grad]

theorem F_gradient [DecidableEq I] {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    deriv (F m) r = ∫ z, ∑ i, grad m i z ∂law r := by
  let J := fun z => ∑ i, Model.resid r i z * pay m i z
  have hJ : Measurable J := by
    have hm := pay_meas m
    unfold J Model.resid
    fun_prop
  rw [(F_deriv m hr).deriv]
  calc
    _ = (∫ z, J z ∂law r) / (1-r^2) := by
      rw [integral_param r hJ, ← integral_div]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      unfold R Smooth.L J
      dsimp only
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [speed_resid hr, pay]
      change _ = _ * (m.g z.1 * _) / _
      ring
    _ = _ := by
      have h := Set.Ioo_subset_Icc_self hr
      unfold J
      rw [integral_finsetSum _ (fun i _ => pay_resid m h i),
        integral_finsetSum _ (fun i _ => grad_int m r i), Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by
        rw [ibp m h i, mul_div_cancel_left₀ _ (noise_pos hr).ne']

def energy (x : Space I) := ∑ i, (m.d x i)^2

theorem energy_int : Integrable (energy m) (std I) := by
  have h := m.dcont
  refine Integrable.of_bound (by unfold energy; fun_prop) 1 (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ energy m x from
    Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact m.unit x

theorem energy_bound {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    (∫ z, ∑ i, grad m i z ∂law r) ≤ ∫ x, energy m x ∂std I := by
  have hp : MeasurePreserving (@Prod.fst (Space I) (Space I)) (law r) (std I) :=
    ⟨measurable_fst, fst_law r⟩
  have hq : MeasurePreserving (@Prod.snd (Space I) (Space I)) (law r) (std I) :=
    ⟨measurable_snd, snd_law hr⟩
  have hi : Integrable (fun z => energy m z.1) (law r) := hp.integrable_comp_of_integrable (energy_int m)
  have hj : Integrable (fun z => energy m z.2) (law r) := hq.integrable_comp_of_integrable (energy_int m)
  have he := integral_map hp.measurable.aemeasurable (f := energy m)
    (by rw [hp.map_eq]; exact (energy_int m).aestronglyMeasurable)
  have hf := integral_map hq.measurable.aemeasurable (f := energy m)
    (by rw [hq.map_eq]; exact (energy_int m).aestronglyMeasurable)
  rw [hp.map_eq] at he
  rw [hq.map_eq] at hf
  calc
    _ ≤ ∫ z, (energy m z.1 + energy m z.2) / 2 ∂law r := by
      refine integral_mono (integrable_finsetSum _ (fun i _ => grad_int m r i))
        ((hi.add hj).div_const 2) (fun z => ?_)
      change _ ≤ (energy m z.1 + energy m z.2) / 2
      unfold energy
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_le_sum fun i _ => by
        unfold grad
        nlinarith [sq_nonneg (m.d z.1 i - m.d z.2 i)]
    _ = _ := by
      rw [integral_div, integral_add hi hj, ← he, ← hf]
      ring

theorem poincare [DecidableEq I] :
    (∫ x, m.g x ^ 2 ∂std I) - (∫ x, m.g x ∂std I)^2 ≤ ∫ x, energy m x ∂std I := by
  obtain ⟨r,hr,h⟩ := exists_deriv_eq_slope (F m) zero_lt_one (F_cont m).continuousOn
    (fun x hx => (F_deriv m hx).differentiableAt.differentiableWithinAt)
  rw [F_gradient m hr, F_zero, F_one, sub_zero, div_one] at h
  exact h.symm.le.trans (energy_bound m (Set.Ioo_subset_Icc_self hr))

end
end SharpHot

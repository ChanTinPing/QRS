module

public import GaussianPairLaw
public import FiniteField
@[expose] public section

/-!
# Finite spin model and field derivatives

We keep the prior on the original labels. This allows zero weights and
coincident spin images. The unnormalized joint weights give a common
description for the conditional shift estimate and the two derivatives.
-/

namespace SignedProof

open GaussianPairLaw MeasureTheory Real
noncomputable section

variable {U I : Type} [Fintype U] [Fintype I]

structure Model (U I : Type) [Fintype U] [Fintype I] where
  p : U → ℝ
  A : U → I → ℝ
  v : ℝ
  hp : ∀ u, 0 ≤ p u
  ht : ∑ u, p u = 1
  hA : ∀ u, ∑ i, A u i ^ 2 ≤ 1
  hv : 0 < v

namespace Model

variable (m : Model U I)

def q := FiniteField.q m.A
def w := FiniteField.tilt m.p m.A m.v
def F := GaussianPairLaw.free m.w m.q
def P (a : ℝ) (z : Pair I) := Covariance.thermal (m.w z.1) (m.w z.2) m.q a
def dot (x : Space I) (u : U) := ∑ i, x i * m.A u i
def B (x : Space I) := Covariance.norm m.p (m.dot x) m.v
def raw (a : ℝ) (z : Pair I) (s : U × U) :=
  m.p s.1 * m.p s.2 * exp (m.v * m.dot z.1 s.1 + m.v * m.dot z.2 s.2 - a * m.q s.1 s.2)
def total (a : ℝ) (z : Pair I) := ∑ s, m.raw a z s

def phi (s : U × U) := 1 - m.q s.1 s.2

theorem q_dot (u v : U) : m.q u v = ∑ i, m.A u i * m.A v i := by
  unfold q FiniteField.q
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem q_symm (u v : U) : m.q u v = m.q v u := m.q_dot u v

theorem q_bound (u v : U) : |m.q u v| ≤ 1 := by
  unfold q FiniteField.q
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, (m.A u i ^ 2 + m.A v i ^ 2) * (1 / 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (m.A u i + m.A v i), sq_nonneg (m.A u i - m.A v i)]
    _ ≤ _ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
      linarith [m.hA u, m.hA v]

theorem A_bound (u : U) (i : I) : |m.A u i| ≤ 1 := by
  have h := (Finset.single_le_sum (f := fun j => m.A u j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans (m.hA u)
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem B_pos (x : Space I) : 0 < m.B x :=
  Covariance.norm_pos m.hp (by rw [m.ht]; exact one_ne_zero) _ _

theorem w_nonneg (x : Space I) (u : U) : 0 ≤ m.w x u :=
  div_nonneg (mul_nonneg (m.hp _) (exp_pos _).le) (m.B_pos x).le

theorem w_total (x : Space I) : ∑ u, m.w x u = 1 :=
  Covariance.law_total m.hp (by rw [m.ht]; exact one_ne_zero) _ _

theorem w_cont (u : U) : Continuous fun x => m.w x u := by
  have hRay (v : U) : Continuous (fun x : Space I => Covariance.ray m.p (m.dot x) m.v v) := by
    unfold Covariance.ray dot
    fun_prop
  have hB : Continuous (m.B) := by
    change Continuous (fun x : Space I => ∑ v, Covariance.ray m.p (m.dot x) m.v v)
    fun_prop
  exact (hRay u).div hB (fun x => (m.B_pos x).ne')

theorem w_meas (u : U) : Measurable fun x => m.w x u := (m.w_cont u).measurable

theorem pos (a : ℝ) (z : Pair I) : ∀ s, 0 ≤ m.P a z s :=
  Covariance.thermal_nonneg (m.w_nonneg _) (m.w_nonneg _) _ _

theorem sum_one (a : ℝ) (z : Pair I) : ∑ s, m.P a z s = 1 :=
  Covariance.thermal_total (m.w_nonneg _) (m.w_total _) (m.w_nonneg _) (m.w_total _) _ _

theorem total_pos (a : ℝ) (z : Pair I) : 0 < m.total a z := by
  have hn : ∑ s, Covariance.base m.p m.p s ≠ 0 := by
    rw [Covariance.base_total m.ht m.ht]; exact one_ne_zero
  exact GaussianShift.partition_pos_aux (Covariance.base_nonneg m.hp m.hp) hn
    (fun s => m.v * m.dot z.1 s.1 + m.v * m.dot z.2 s.2 - a * m.q s.1 s.2)

theorem unnormalized (a : ℝ) (z : Pair I) (s : U × U) :
    Covariance.ray (Covariance.base (m.w z.1) (m.w z.2))
      (fun x => -Covariance.overlap m.q x) a s = m.raw a z s / (m.B z.1 * m.B z.2) := by
  change ((m.p s.1 * exp (m.v * m.dot z.1 s.1) / m.B z.1) *
    (m.p s.2 * exp (m.v * m.dot z.2 s.2) / m.B z.2)) *
      exp (a * -m.q s.1 s.2) = _
  unfold raw
  rw [sub_eq_add_neg, ← mul_neg, exp_add, exp_add]
  ring

theorem norm_eq (a : ℝ) (z : Pair I) :
    Covariance.norm (Covariance.base (m.w z.1) (m.w z.2))
      (fun x => -Covariance.overlap m.q x) a = m.total a z / (m.B z.1 * m.B z.2) := by
  unfold Covariance.norm total
  simp_rw [m.unnormalized]
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem prob (a : ℝ) (z : Pair I) (s : U × U) :
    m.P a z s = m.raw a z s / m.total a z := by
  unfold P Covariance.thermal Covariance.law
  rw [m.unnormalized, m.norm_eq]
  exact div_div_div_cancel_right₀ (mul_pos (m.B_pos _) (m.B_pos _)).ne' _ _

theorem prob_cont (a : ℝ) (s : U × U) : Continuous fun z => m.P a z s := by
  have hRaw (u : U × U) : Continuous (fun z : Pair I => m.raw a z u) := by
    unfold raw dot
    fun_prop
  have hTotal : Continuous (m.total a) := by
    change Continuous (fun z : Pair I => ∑ u, m.raw a z u)
    fun_prop
  simp_rw [m.prob]
  exact (hRaw s).div hTotal (fun z => (m.total_pos a z).ne')

theorem free_eq (a : ℝ) (z : Pair I) :
    Covariance.free (m.w z.1) (m.w z.2) m.q a =
      log (m.total a z) - log (m.B z.1) - log (m.B z.2) := by
  rw [Covariance.free_eq]
  dsimp only
  rw [m.norm_eq, log_div (m.total_pos a z).ne' (mul_pos (m.B_pos _) (m.B_pos _)).ne',
    log_mul (m.B_pos _).ne' (m.B_pos _).ne']
  ring

theorem prob_swap (a : ℝ) (z : Pair I) (u v : U) :
    m.P a z.swap (v, u) = m.P a z (u, v) := by
  have e (i j : U) : m.raw a z.swap (j, i) = m.raw a z (i, j) := by
    simp only [raw, Prod.fst_swap, Prod.snd_swap, m.q_symm j i]
    rw [mul_comm (m.p j), add_comm]
  have et : m.total a z.swap = m.total a z := by
    unfold total
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [e]
  rw [m.prob, m.prob, et, e]

/-- Every normalized finite mean admits a covariance derivative along a
differentiable field path. -/
theorem mean_diff (a : ℝ) (z : ℝ → Pair I) (t : ℝ) (d f : U × U → ℝ)
    (hd : ∀ s, HasDerivAt (fun b => m.raw a (z b) s) (m.raw a (z t) s * d s) t) :
    HasDerivAt (fun b => Covariance.mean (m.P a (z b)) f)
      (Covariance.cov (m.P a (z t)) f d) t := by
  have he (b : ℝ) (g : U × U → ℝ) : Covariance.mean (m.P a (z b)) g =
      Covariance.mean (m.raw a (z b)) g / m.total a (z b) := by
    unfold Covariance.mean
    rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by rw [m.prob]; ring
  have hden : HasDerivAt (fun b => m.total a (z b))
      (Covariance.mean (m.raw a (z t)) d) t := HasDerivAt.fun_sum (fun i _ => hd i)
  have hnum : HasDerivAt (fun b => Covariance.mean (m.raw a (z b)) f)
      (Covariance.mean (m.raw a (z t)) (fun s => f s * d s)) t :=
    HasDerivAt.fun_sum fun i _ => ((hd i).mul_const (f i)).congr_deriv (by ring)
  have hn := (m.total_pos a (z t)).ne'
  simp only [Covariance.cov, he]
  exact (hnum.div hden hn).congr_deriv (by field_simp)

def obs (h : U × U → ℝ) (i : I) (s : U × U) := h s * m.A s.2 i
def response (a : ℝ) (h : U × U → ℝ) (i : I) (z : Pair I) :=
  Covariance.cov (m.P a z) (m.obs h i) (fun s => m.v * m.A s.1 i)

def pay (a : ℝ) (h : U × U → ℝ) (i : I) (z : Pair I) :=
  Covariance.mean (m.P a z) (m.obs h i)

theorem pay_diff [DecidableEq I] (a : ℝ) (h : U × U → ℝ) (i : I)
    (y x : Space I) (t : ℝ) :
    HasDerivAt (fun b => m.pay a h i (Function.update x i b, y))
      (m.response a h i (Function.update x i t, y)) t := by
  refine m.mean_diff a (fun b => (Function.update x i b, y)) t _ _ (fun s => ?_)
  have hd : HasDerivAt (fun b => m.dot (Function.update x i b) s.1) (m.A s.1 i) t := by
    have hx (j : I) : HasDerivAt (fun b => Function.update x i b j * m.A s.1 j)
        (if j = i then m.A s.1 i else 0) t := by
      by_cases hji : j = i
      · subst j
        simpa only [Function.update_self, ite_true] using
          (hasDerivAt_mul_const (x := t) (m.A s.1 i))
      · simp [hji]
        exact hasDerivAt_const _ _
    simpa only [dot, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using
      HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hx i)
  have h1 := (((hd.const_mul m.v).add_const (m.v * m.dot y s.2)).sub_const
    (a * m.q s.1 s.2)).exp
  unfold raw
  exact (h1.const_mul _).congr_deriv (mul_assoc _ _ _).symm

theorem raw_gradient (a : ℝ) (z : ℝ → Pair I) (t : ℝ) (d : I → ℝ)
    (hx : ∀ b, (z b).1 = (z t).1)
    (hy : ∀ i, HasDerivAt (fun b => (z b).2 i) (d i) t) (s : U × U) :
    HasDerivAt (fun b => m.raw a (z b) s)
      (m.raw a (z t) s * (m.v * m.dot d s.2)) t := by
  have hd : HasDerivAt (fun b => m.dot (z b).2 s.2) (m.dot d s.2) t :=
    HasDerivAt.fun_sum (fun i _ => (hy i).mul_const _)
  have h1 := (((hd.const_mul m.v).const_add (m.v * m.dot (z t).1 s.1)).sub_const
    (a * m.q s.1 s.2)).exp
  unfold raw
  conv => arg 1; ext b; rw [hx b]
  exact (h1.const_mul _).congr_deriv (mul_assoc _ _ _).symm

def marginal (i : I) (x : Space I) := Covariance.mean (m.w x) (fun u => m.A u i)
def grad (a : ℝ) (i : I) (z : Pair I) :=
  m.v * (m.pay a (fun _ => 1) i z - m.marginal i z.2)

theorem free_gradient (a : ℝ) (z : ℝ → Pair I) (t : ℝ) (d : I → ℝ)
    (hx : ∀ b, (z b).1 = (z t).1)
    (hy : ∀ i, HasDerivAt (fun b => (z b).2 i) (d i) t) :
    HasDerivAt (fun b => Covariance.free (m.w (z b).1) (m.w (z b).2) m.q a)
      (∑ i, d i * m.grad a i (z t)) t := by
  have hu (u : U) : HasDerivAt (fun b => m.dot (z b).2 u) (m.dot d u) t :=
    HasDerivAt.fun_sum (fun i _ => (hy i).mul_const _)
  have hB : HasDerivAt (fun b => m.B (z b).2)
      (∑ u, m.p u * (exp (m.v * m.dot (z t).2 u) * (m.v * m.dot d u))) t :=
    HasDerivAt.fun_sum (fun u _ => ((hu u).const_mul m.v).exp.const_mul (m.p u))
  have hT : HasDerivAt (fun b => m.total a (z b))
      (∑ s, m.raw a (z t) s * (m.v * m.dot d s.2)) t :=
    HasDerivAt.fun_sum (fun s _ => m.raw_gradient a z t d hx hy s)
  have h0 : HasDerivAt (fun b => log (m.B (z b).1)) 0 t := by
    conv => arg 1; ext b; rw [hx b]
    exact hasDerivAt_const _ _
  simp_rw [m.free_eq]
  refine (((hT.log (m.total_pos a (z t)).ne').fun_sub h0).fun_sub
    (hB.log (m.B_pos (z t).2).ne')).congr_deriv ?_
  simp only [grad, pay, marginal, obs, one_mul, Covariance.mean, m.prob,
    mul_sub, Finset.sum_sub_distrib, div_eq_mul_inv, sub_zero]
  congr 1
  · simp only [dot, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · have he (u : U) : m.w (z t).2 u =
        m.p u * exp (m.v * m.dot (z t).2 u) / m.B (z t).2 := rfl
    simp only [he, dot, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem grad_diff [DecidableEq I] (a : ℝ) (i : I) (y x : Space I) (t : ℝ) :
    HasDerivAt (fun b => m.grad a i (Function.update x i b, y))
      (m.v * m.response a (fun _ => 1) i (Function.update x i t, y)) t :=
  ((m.pay_diff a (fun _ => 1) i y x t).sub_const (m.marginal i y)).const_mul m.v

theorem mean_bound {S : Type} [Fintype S] {P f : S → ℝ} {C : ℝ}
    (hp : ∀ i, 0 ≤ P i) (ht : ∑ i, P i = 1) (hf : ∀ i, |f i| ≤ C) :
    |Covariance.mean P f| ≤ C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, P i * C := Finset.sum_le_sum fun i _ => by
      rw [abs_mul, abs_of_nonneg (hp i)]
      exact mul_le_mul_of_nonneg_left (hf i) (hp i)
    _ = C := by rw [← Finset.sum_mul, ht, one_mul]

theorem pay_bound (a : ℝ) {h : U × U → ℝ} (hh : ∀ s, |h s| ≤ 2)
    (i : I) (z : Pair I) : |m.pay a h i z| ≤ 2 := by
  refine mean_bound (m.pos a z) (m.sum_one a z) (fun s => ?_)
  unfold obs
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (m.A_bound s.2 i)).trans (hh s)

theorem grad_bound (a : ℝ) (i : I) (z : Pair I) : |m.grad a i z| ≤ m.v * 3 := by
  have h1 := m.pay_bound a (h := fun _ => 1) (by intro; norm_num) i z
  have h2 : |m.marginal i z.2| ≤ 1 :=
    mean_bound (m.w_nonneg _) (m.w_total _) (fun u => m.A_bound u i)
  rw [grad, abs_mul, abs_of_pos m.hv]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) m.hv.le

theorem response_bound (a : ℝ) {h : U × U → ℝ} (hh : ∀ s, |h s| ≤ 2)
    (i : I) (z : Pair I) : |m.response a h i z| ≤ 4 * m.v := by
  have ho (s : U × U) : |m.obs h i s| ≤ 2 := by
    unfold obs
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (m.A_bound s.2 i)).trans (hh s)
  have hg (s : U × U) : |m.v * m.A s.1 i| ≤ m.v := by
    rw [abs_mul, abs_of_pos m.hv]
    exact mul_le_of_le_one_right m.hv.le (m.A_bound _ _)
  unfold response Covariance.cov
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have hp' := m.pos a z
  have ht' := m.sum_one a z
  have hb (s) : |m.obs h i s * (m.v * m.A s.1 i)| ≤ 2 * m.v := by
    rw [abs_mul]
    exact mul_le_mul (ho s) (hg s) (abs_nonneg _) (by norm_num)
  exact (add_le_add (mean_bound hp' ht' hb)
    (mul_le_mul (mean_bound hp' ht' ho) (mean_bound hp' ht' hg)
      (abs_nonneg _) (by norm_num))).trans (le_of_eq (by ring))

theorem pay_cont (a : ℝ) (h : U × U → ℝ) (i : I) : Continuous (m.pay a h i) := by
  have := m.prob_cont a
  unfold pay Covariance.mean
  fun_prop

theorem response_cont (a : ℝ) (h : U × U → ℝ) (i : I) : Continuous (m.response a h i) := by
  have := m.prob_cont a
  unfold response Covariance.cov Covariance.mean
  fun_prop

theorem grad_cont (a : ℝ) (i : I) : Continuous (m.grad a i) := by
  have := m.w_cont
  have := m.pay_cont a (fun _ => 1) i
  unfold grad marginal Covariance.mean
  fun_prop

def K (a : ℝ) (h : U × U → ℝ) (z : Pair I) := ∑ i, m.response a h i z
def plain (a : ℝ) (z : Pair I) := Covariance.rep (m.P a z) (Covariance.delta m.q)
def wt (a : ℝ) (z : Pair I) := Covariance.rep (m.P a z) (Covariance.weight m.q (fun t => 2 - t))

theorem plain_sign {a : ℝ} (ha : 0 ≤ a) (z : Pair I) : m.plain a z ≤ 0 := by
  have he : Covariance.weight m.q (fun _ => 1) = Covariance.delta m.q := by
    funext x y
    simp [Covariance.weight]
  unfold plain P
  rw [← he, Covariance.thermal_rep]
  exact GaussianShift.first_sign (m.w_nonneg _) (m.w_nonneg _) _ ha

theorem wt_sign {a : ℝ} (ha : 0 ≤ a) (z : Pair I) : m.wt a z ≤ 0 := by
  unfold wt P
  rw [Covariance.thermal_rep]
  exact GaussianShift.second_sign (m.w_nonneg _) (m.w_nonneg _) _
    (fun u v => (abs_le.mp (m.q_bound u v)).2) ha

theorem K_plain (a : ℝ) (z : Pair I) :
    m.v * m.K a (fun _ => 1) z = m.v ^ 2 * m.plain a z / 2 := by
  rw [plain, ← Covariance.trace_eq (m.pos a z) (m.sum_one a z) m.A m.A m.v m.q m.q_dot]
  unfold K Covariance.trace
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Covariance.mixed_eq (m.pos a z) (m.sum_one a z)]
  have hr : Covariance.mean (m.P a z) (fun s => m.v * m.A s.2 i) =
      m.v * Covariance.mean (m.P a z) (m.obs (fun _ => 1) i) := by
    unfold Covariance.mean obs
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold response Covariance.cov
  rw [hr, mul_sub]
  congr 1
  · unfold Covariance.mean obs
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · ring

theorem mean_swap (a : ℝ) (z : Pair I) (f : U × U → ℝ) :
    Covariance.mean (m.P a z.swap) f = Covariance.mean (m.P a z) (fun s => f s.swap) := by
  unfold Covariance.mean
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [m.prob_swap]
  rfl

private theorem phi_response_swap (a : ℝ) (z : Pair I) (i : I) :
    m.response a m.phi i z.swap =
      Covariance.cov (m.P a z) (fun s => m.phi s * m.A s.1 i)
        (fun s => m.v * m.A s.2 i) := by
  have e (s : U × U) : m.obs m.phi i s.swap = m.phi s * m.A s.1 i := by
    unfold obs phi
    rw [Prod.fst_swap, Prod.snd_swap, m.q_symm]
  unfold response Covariance.cov
  simp only [m.mean_swap, e, Prod.fst_swap]

set_option maxHeartbeats 400000 in
private theorem K_weighted_response (a : ℝ) (z : Pair I) :
    m.K a m.phi z + m.K a m.phi z.swap =
      Covariance.response (m.P a z) m.A m.A m.v m.phi := by
  have hd (f g : U × U → ℝ) :
      deriv (fun t => Covariance.mean (Covariance.law (m.P a z) g t) f) 0 =
        Covariance.cov (m.P a z) f g := by
    have hn : ∑ s, m.P a z s ≠ 0 := by rw [m.sum_one]; exact one_ne_zero
    rw [(Covariance.mean_diff (m.pos a z) hn f g 0).deriv, Covariance.law_zero (m.sum_one a z)]
  unfold K Covariance.response
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hd, hd, m.phi_response_swap]
  rfl

theorem K_weighted (a : ℝ) (z : Pair I) :
    -(m.K a m.phi z + m.K a m.phi z.swap) =
      m.v * (GaussianPairLaw.curvature m.w m.q a z - m.wt a z / 2) := by
  calc
    _ = -Covariance.response (m.P a z) m.A m.A m.v m.phi :=
      congrArg Neg.neg (m.K_weighted_response a z)
    _ = _ := Covariance.response_weighted (m.pos a z) (m.sum_one a z) m.A m.A m.v m.q m.q_dot


end Model
end
end SignedProof

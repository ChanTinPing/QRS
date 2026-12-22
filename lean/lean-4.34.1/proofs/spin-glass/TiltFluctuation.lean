module

public import GaussianFluctuation
public import SignedThermal
@[expose] public section

/-!
# Mean absolute fluctuation of a diagonal tilted pressure

Both factors use the same Gaussian field. Its derivative therefore has one
contribution from each replica and two from the one-replica normalizer.
-/

namespace FiniteField

open GaussianPairLaw MeasureTheory Real SignedProof
noncomputable section

variable {U I : Type} [Fintype U] [Fintype I]

private theorem mean_sq_ball {S : Type} [Fintype S] {P : S → ℝ} (hp : ∀ u, 0 ≤ P u)
    (ht : ∑ u, P u = 1) (A : S → I → ℝ) {C : ℝ} (hA : ∀ u, ∑ i, A u i ^ 2 ≤ C) :
    ∑ i, (Covariance.mean P (fun u => A u i)) ^ 2 ≤ C := by
  have hj (i : I) : (Covariance.mean P (fun u => A u i)) ^ 2 ≤
      ∑ u, P u * (A u i) ^ 2 := by
    let b := Covariance.mean P (fun u => A u i)
    calc
      b ^ 2 = ∑ u, (P u * A u i * (2 * b) - P u * b ^ 2) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ht]
        change b ^ 2 = b * (2 * b) - 1 * b ^ 2
        ring
      _ ≤ _ := Finset.sum_le_sum fun u _ => by
        nlinarith [mul_nonneg (hp u) (sq_nonneg (A u i - b))]
  refine (Finset.sum_le_sum fun i _ => hj i).trans ?_
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ u, P u * C := Finset.sum_le_sum fun u _ => by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hA u) (hp u)
    _ = C := by rw [← Finset.sum_mul, ht, one_mul]

variable (m : Model U I) (a : ℝ)

/-- Sum of the two replica coordinates appearing in the pressure derivative. -/
def pairVec (s : U × U) (i : I) := m.A s.1 i + m.A s.2 i

def pressureGrad (x : Space I) (i : I) :=
  m.v / a * (Covariance.mean (m.P a (x,x)) (fun s => pairVec m s i) -
    2 * m.marginal i x)

theorem pressureGrad_bound (x : Space I) :
    ∑ i, (pressureGrad m a x i)^2 ≤ (4*m.v/a)^2 := by
  have h : ∀ s, ∑ i, pairVec m s i ^ 2 ≤ 4 := by
    intro s
    calc
      _ ≤ ∑ i, 2 * (m.A s.1 i ^ 2 + m.A s.2 i ^ 2) :=
        Finset.sum_le_sum fun i _ => by
          unfold pairVec
          nlinarith [sq_nonneg (m.A s.1 i - m.A s.2 i)]
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        linarith [m.hA s.1, m.hA s.2]
  let b (i : I) := Covariance.mean (m.P a (x,x)) (fun s => pairVec m s i)
  have hb : ∑ i, b i ^ 2 ≤ 4 := mean_sq_ball (m.pos _ _) (m.sum_one _ _) _ h
  have hc : ∑ i, (m.marginal i x)^2 ≤ 1 := mean_sq_ball (m.w_nonneg _) (m.w_total _) _ m.hA
  have hd : ∑ i, (b i - 2 * m.marginal i x)^2 ≤ 16 := by
    calc
      _ ≤ ∑ i, (2 * b i ^ 2 + 8 * (m.marginal i x)^2) :=
        Finset.sum_le_sum fun i _ => by
          nlinarith [sq_nonneg (b i + 2 * m.marginal i x)]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        linarith
  simp only [pressureGrad, mul_pow, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hd (sq_nonneg (m.v / a))).trans (by ring_nf; exact le_rfl)

theorem pressureGrad_cont : Continuous (pressureGrad m a) := by
  apply continuous_pi
  intro i
  have hp (s : U × U) : Continuous fun x => m.P a (x,x) s :=
    (m.prob_cont a s).comp (continuous_id.prodMk continuous_id)
  have hw := m.w_cont
  unfold pressureGrad SignedProof.Model.marginal Covariance.mean
  fun_prop

private theorem log_sum_direction {S : Type} [Fintype S] (r : ℝ → S → ℝ)
    (t c : ℝ) (p : S → ℝ) (A : S → I → ℝ) (y : Space I)
    (hr : 0 < ∑ u, r t u) (hp : ∀ u, p u = r t u / ∑ w, r t w)
    (hd : ∀ u, HasDerivAt (fun s => r s u)
      (r t u * (c * ∑ i, y i * A u i)) t) :
    HasDerivAt (fun s => log (∑ u, r s u))
      (∑ i, c * Covariance.mean p (fun u => A u i) * y i) t := by
  have h : HasDerivAt (fun s => ∑ u, r s u)
      (∑ u, r t u * (c * ∑ i, y i * A u i)) t :=
    HasDerivAt.fun_sum fun u _ => hd u
  refine (h.log hr.ne').congr_deriv ?_
  simp only [Covariance.mean, hp, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def pressure (x : Space I) := Covariance.free (m.w x) (m.w x) m.q a / a

theorem pressure_formula (x : Space I) :
    pressure m a x = (log (m.total a (x,x)) - log (m.B x) - log (m.B x)) / a :=
  congrArg (· / a) (m.free_eq a (x,x))

theorem pressure_diff (x : ℝ → Space I) (t : ℝ) (y : Space I)
    (hy : ∀ i, HasDerivAt (fun s => x s i) (y i) t) :
    HasDerivAt (fun s => pressure m a (x s)) (∑ i, pressureGrad m a (x t) i * y i) t := by
  have hu (u : U) : HasDerivAt (fun s => m.dot (x s) u) (m.dot y u) t :=
    HasDerivAt.fun_sum (fun i _ => (hy i).mul_const _)
  have hB : HasDerivAt (fun s => log (m.B (x s)))
      (∑ i, m.v * m.marginal i (x t) * y i) t := by
    refine log_sum_direction (fun s => Covariance.ray m.p (m.dot (x s)) m.v)
      t m.v (m.w (x t)) m.A y (m.B_pos _) (fun _ => rfl) (fun u => ?_)
    exact (((hu u).const_mul m.v).exp.const_mul (m.p u)).congr_deriv (mul_assoc _ _ _).symm
  have hT : HasDerivAt (fun s => log (m.total a (x s,x s)))
      (∑ i, m.v * Covariance.mean (m.P a (x t,x t)) (fun u => pairVec m u i) * y i) t := by
    refine log_sum_direction (fun s => m.raw a (x s,x s))
      t m.v (m.P a (x t,x t)) (pairVec m) y (m.total_pos _ _) (m.prob _ _) (fun u => ?_)
    have h := ((((hu u.1).const_mul m.v).fun_add ((hu u.2).const_mul m.v)).sub_const
      (a * m.q u.1 u.2)).exp
    refine (h.const_mul (m.p u.1 * m.p u.2)).congr_deriv ?_
    simp only [pairVec, mul_add, Finset.sum_add_distrib, SignedProof.Model.raw,
      SignedProof.Model.dot]
    ring
  simp_rw [pressure_formula]
  refine (((hT.fun_sub hB).fun_sub hB).div_const a).congr_deriv ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by unfold pressureGrad; ring

theorem pressure_integrable (ha : 0 < a) : Integrable (pressure m a) (std I) := by
  have hT : Continuous fun x => m.total a (x,x) := by
    unfold SignedProof.Model.total SignedProof.Model.raw SignedProof.Model.dot
    fun_prop
  have hB : Continuous m.B := by
    unfold SignedProof.Model.B Covariance.norm Covariance.ray SignedProof.Model.dot
    fun_prop
  have hc : Continuous (pressure m a) := by
    have ht := hT.log (fun x => (m.total_pos a (x,x)).ne')
    have hb := hB.log (fun x => (m.B_pos x).ne')
    rw [show pressure m a = _ from funext (pressure_formula m a)]
    exact ((ht.sub hb).sub hb).div_const a
  refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro x
  rw [Real.norm_eq_abs, pressure, abs_div, abs_of_pos ha, div_le_iff₀ ha, one_mul]
  exact Covariance.free_bound (m.w_nonneg _) (m.w_total _) (m.w_nonneg _) (m.w_total _)
    m.q m.q_bound ha.le

/-- Dimension-free mean absolute deviation of the normalized two-replica
pressure under a common standard Gaussian field. -/
theorem tilt_fluctuation [DecidableEq I]
    (p : U → ℝ) (A : U → I → ℝ) (hp : ∀ u, 0 ≤ p u) (ht : ∑ u, p u = 1)
    (hA : ∀ u, ∑ i, (A u i)^2 ≤ 1) {v a : ℝ} (hv : 0 < v) (ha : 0 < a) :
    let g := fun x => Covariance.free (tilt p A v x) (tilt p A v x) (q A) a / a
    (∫ x, |g x - ∫ y, g y ∂std I| ∂std I) ≤ 2 * (4*v/a) := by
  let M : Model U I := ⟨p, A, v, hp, ht, hA, hv⟩
  exact gaussian_fluctuation (pressure M a) (pressureGrad M a)
    (pressure_integrable M a ha) (pressureGrad_cont M a) (pressure_diff M a)
    (by positivity) (pressureGrad_bound M a)

end
end FiniteField

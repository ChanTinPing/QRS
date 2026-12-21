module

public import PowerTiltTerminal
@[expose] public section

/-!
# A smooth upper test for a fixed negative threshold

Truncating the exponential at one avoids the singularity of the
logarithm on a null event. Its negative logarithm, divided by 4v, is
bounded and has gradient of Euclidean norm at most one.
-/

namespace PowerTilt
open GaussianPairLaw MeasureTheory Real SignedProof
noncomputable section
variable {U I : Type} [Fintype U] [Fintype I]

def soft (v a t : ℝ) := exp (-v * max (t+a) 0)
theorem soft_cont (v a : ℝ) : Continuous (soft v a) := by unfold soft; fun_prop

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

def mass (x : Space I) :=
  FiniteField.pair (m.w x) (fun s => soft m.v a (m.q s.1 s.2))

theorem mass_range (ha : a ≤ 1) (x : Space I) :
    mass m a x ∈ Set.Icc (exp (-2*m.v)) 1 := by
  let w := Covariance.base (m.w x) (m.w x)
  have hw := Covariance.base_nonneg (m.w_nonneg x) (m.w_nonneg x)
  have ht : ∑ s, w s = 1 := Covariance.base_total (m.w_total x) (m.w_total x)
  constructor
  · have he : exp (-2*m.v) = ∑ s, w s * exp (-2*m.v) := by
      rw [← Finset.sum_mul, ht, one_mul]
    refine he.le.trans (Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (hw s))
    have hh : max (m.q s.1 s.2 + a) 0 ≤ 2 :=
      max_le (by linarith [(abs_le.mp (m.q_bound s.1 s.2)).2]) (by norm_num)
    nlinarith [m.hv]
  · refine (Finset.sum_le_sum fun s _ => mul_le_of_le_one_right (hw s) ?_).trans_eq ht
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr m.hv.le) (le_max_right _ _))

private def raw (x : Space I) (s : U × U) :=
  m.p s.1 * m.p s.2 * soft m.v a (m.q s.1 s.2) * exp (m.v*m.dot x s.1 + m.v*m.dot x s.2)
private def total (x : Space I) := ∑ s, raw m a x s

private theorem total_pos (x : Space I) : 0 < total m a x := by
  have ht : ∑ s, Covariance.base m.p m.p s ≠ 0 :=
    (Covariance.base_total m.ht m.ht).trans_ne one_ne_zero
  have hh := GaussianShift.partition_pos_aux (Covariance.base_nonneg m.hp m.hp) ht
    (fun s => (-m.v * max (m.q s.1 s.2 + a) 0) + (m.v*m.dot x s.1 + m.v*m.dot x s.2))
  simpa only [GaussianShift.partition, total, raw, soft, Covariance.base, exp_add, mul_assoc] using hh

private def prob (x : Space I) (s : U × U) := raw m a x s / total m a x

private theorem prob_nonneg (x : Space I) (s : U × U) : 0 ≤ prob m a x s :=
  div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (m.hp _) (m.hp _)) (exp_pos _).le)
    (exp_pos _).le) (total_pos m a x).le

private theorem prob_total (x : Space I) : ∑ s, prob m a x s = 1 := by
  unfold prob
  rw [← Finset.sum_div]
  exact div_self (total_pos m a x).ne'

private theorem prob_cont (s : U × U) : Continuous fun x => prob m a x s := by
  have hRaw (u : U × U) : Continuous (fun x : Space I => raw m a x u) := by
    unfold raw Model.dot
    fun_prop
  have hTotal : Continuous (total m a) := by
    change Continuous (fun x : Space I => ∑ u, raw m a x u)
    fun_prop
  exact (hRaw s).div hTotal (fun x => (total_pos m a x).ne')

private def pairVec (s : U × U) (i : I) := m.A s.1 i + m.A s.2 i

private def pressureGrad (x : Space I) (i : I) :=
  (-1/4) * (Covariance.mean (prob m a x) (fun s => pairVec m s i) -
    2 * m.marginal i x)

private theorem pressureGrad_bound (x : Space I) :
    ∑ i, (pressureGrad m a x i)^2 ≤ 1 := by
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
  let b (i : I) := Covariance.mean (prob m a x) (fun s => pairVec m s i)
  have hb : ∑ i, b i ^ 2 ≤ 4 := mean_sq_ball (prob_nonneg m a x) (prob_total m a x) _ h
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
  exact (mul_le_mul_of_nonneg_left hd (sq_nonneg ((-1/4)))).trans (by norm_num)

private theorem pressureGrad_cont : Continuous (pressureGrad m a) := by
  apply continuous_pi
  intro i
  have hp (s : U × U) : Continuous fun x => prob m a x s :=
    prob_cont m a s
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

private def pressure (x : Space I) := log (mass m a x) / (-(4*m.v))

private theorem pressure_formula (x : Space I) :
    pressure m a x = (log (total m a x) - log (m.B x) - log (m.B x)) / (-(4*m.v)) := by
  have he : mass m a x = total m a x / m.B x / m.B x := by
    unfold total
    rw [Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    change (m.p s.1 * exp (m.v * m.dot x s.1) / m.B x *
      (m.p s.2 * exp (m.v * m.dot x s.2) / m.B x)) * _ = _
    rw [raw, exp_add]
    ring
  rw [pressure, he, log_div (div_pos (total_pos m a x) (m.B_pos x)).ne' (m.B_pos x).ne',
    log_div (total_pos m a x).ne' (m.B_pos x).ne']

private theorem pressure_diff (x : ℝ → Space I) (t : ℝ) (y : Space I)
    (hy : ∀ i, HasDerivAt (fun s => x s i) (y i) t) :
    HasDerivAt (fun s => pressure m a (x s)) (∑ i, pressureGrad m a (x t) i * y i) t := by
  have hu (u : U) : HasDerivAt (fun s => m.dot (x s) u) (m.dot y u) t :=
    HasDerivAt.fun_sum (fun i _ => (hy i).mul_const _)
  have hB : HasDerivAt (fun s => log (m.B (x s)))
      (∑ i, m.v * m.marginal i (x t) * y i) t := by
    refine log_sum_direction (fun s => Covariance.ray m.p (m.dot (x s)) m.v)
      t m.v (m.w (x t)) m.A y (m.B_pos _) (fun _ => rfl) (fun u => ?_)
    exact (((hu u).const_mul m.v).exp.const_mul (m.p u)).congr_deriv (mul_assoc _ _ _).symm
  have hT : HasDerivAt (fun s => log (total m a (x s)))
      (∑ i, m.v * Covariance.mean (prob m a (x t)) (fun u => pairVec m u i) * y i) t := by
    refine log_sum_direction (fun s => raw m a (x s))
      t m.v (prob m a (x t)) (pairVec m) y (total_pos m a _) (fun _ => rfl) (fun u => ?_)
    have h := (((hu u.1).const_mul m.v).fun_add ((hu u.2).const_mul m.v)).exp
    refine (h.const_mul (m.p u.1 * m.p u.2 * soft m.v a (m.q u.1 u.2))).congr_deriv ?_
    simp only [pairVec, mul_add, Finset.sum_add_distrib, raw,
      SignedProof.Model.dot]
    ring
  simp_rw [pressure_formula]
  refine (((hT.fun_sub hB).fun_sub hB).div_const (-(4*m.v))).congr_deriv ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by
    have hv := m.hv
    unfold pressureGrad
    field_simp
    ring


private theorem pressure_range (ha : a ≤ 1) (x : Space I) :
    pressure m a x ∈ Set.Icc (0:ℝ) 1 := by
  have h := mass_range m a ha x
  have hp := (exp_pos _).trans_le h.1
  have hl := log_le_log (exp_pos _) h.1
  rw [log_exp] at hl
  unfold pressure
  refine ⟨div_nonneg_of_nonpos (log_nonpos hp.le h.2) (by linarith [m.hv]), ?_⟩
  rw [div_le_iff_of_neg (by linarith [m.hv] : -(4*m.v) < 0)]
  linarith [m.hv]

def model (ha : a ≤ 1) : Smooth I where
  g := pressure m a
  d := pressureGrad m a
  cont := by
    have hw := m.w_cont
    have hm : Continuous (mass m a) := by
      unfold mass FiniteField.pair Covariance.mean Covariance.base
      fun_prop
    exact (hm.log (fun x => ((exp_pos _).trans_le (mass_range m a ha x).1).ne')).div_const _
  dcont := pressureGrad_cont m a
  range := pressure_range m a ha
  unit := pressureGrad_bound m a
  diff := pressure_diff m a

theorem model_eq (ha : a ≤ 1) (x : Space I) :
    (model m a ha).g x = log (mass m a x) / (-(4*m.v)) := rfl

theorem model_tail (ha : a ≤ 1) (x : Space I) :
    (model m a ha).tail m.v x = mass m a x := by
  rw [Smooth.tail, model_eq]
  have hv := m.hv
  rw [show -(4*m.v*(log (mass m a x) / -(4*m.v))) = log (mass m a x) by field_simp]
  exact exp_log ((exp_pos _).trans_le (mass_range m a ha x).1)

end
end PowerTilt

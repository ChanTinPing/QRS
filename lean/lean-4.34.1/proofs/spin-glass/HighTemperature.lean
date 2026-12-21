module

public import SpinChain
public import OddGaussian
@[expose] public section

/-!
# High-temperature second moment on a finite Gaussian graph

All sites are Boolean spins. Each ordered pair carries an independent
Gaussian amplitude, which may vanish. A one-site spin flip gives the
oddness needed to bound the squared correlation using its star alone.
-/

namespace SpinChain

open Real MeasureTheory GaussianFloor FiniteField
noncomputable section

variable {L : ℕ}

namespace Hot

abbrev Input (L : ℕ) := Edge L → ℝ

def weight (c : Input L) (x j : Fin L) := c (x,j)^2 + c (j,x)^2

theorem weight_nn (c : Input L) (x j : Fin L) : 0 ≤ weight c x j :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

variable (c : Input L) (x y : Fin L)

def raw (g : Input L) (s : Spin L) :=
  exp (∑ e, c e * g e * bond s e)

def total (g : Input L) := ∑ s, raw c g s

def gibbs (g : Input L) (s : Spin L) := raw c g s / total c g

theorem gibbs_eq (g : Input L) :
    gibbs c g = tilt (fun _ => 1) bond 1 (diag c g) := by
  funext s
  simp [gibbs, total, raw, tilt, Covariance.law, Covariance.ray, Covariance.norm, diag_apply]

private theorem total_pos (g : Input L) : 0 < total c g :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

theorem gibbs_nonneg (g : Input L) (s : Spin L) : 0 ≤ gibbs c g s :=
  div_nonneg (exp_pos _).le (total_pos c g).le

theorem gibbs_total (g : Input L) : ∑ s, gibbs c g s = 1 := by
  unfold gibbs
  rw [← Finset.sum_div]
  exact div_self (total_pos c g).ne'

private theorem gibbs_cont (s : Spin L) : Continuous fun g => gibbs c g s := by
  have hraw (u : Spin L) : Continuous (fun g => raw c g u) := by
    unfold raw
    fun_prop
  have htotal : Continuous (total c) := by
    change Continuous (fun g => ∑ u, raw c g u)
    fun_prop
  exact (hraw s).div htotal (fun g => (total_pos c g).ne')

def corr (g : Input L) :=
  Covariance.mean (gibbs c g) (fun s => bond s (x,y))

def square := ∫ g, corr c x y g ^ 2 ∂std (Edge L)

theorem corr_cont : Continuous (corr c x y) := by
  have := gibbs_cont c
  unfold corr Covariance.mean
  fun_prop

theorem corr_abs (g : Input L) : |corr c x y g| ≤ 1 := by
  unfold corr Covariance.mean
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul, bond, abs_sign, abs_of_nonneg (gibbs_nonneg c g _), mul_one]
  exact (gibbs_total c g).le

theorem corr_sq_int : Integrable (fun g => corr c x y g ^ 2) (std (Edge L)) := by
  refine .of_bound ((corr_cont c x y).pow 2).aestronglyMeasurable 1 (ae_of_all _ ?_)
  intro g
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (corr_abs c x y g)

theorem square_nonneg : 0 ≤ square c x y := integral_nonneg fun _ => sq_nonneg _

private def flip (s : Spin L) (i : Fin L) := if i = x then !(s i) else s i

private def invol : Equiv (Spin L) (Spin L) where
  toFun := flip x
  invFun := flip x
  left_inv s := by funext i; by_cases h : i = x <;> simp [flip, h]
  right_inv s := by funext i; by_cases h : i = x <;> simp [flip, h]

private theorem flip_sign (s : Spin L) (i : Fin L) :
    sign (flip x s) i = if i = x then -sign s i else sign s i := by
  simp only [sign, i.isLt, ↓reduceDIte, Fin.eta, flip]
  by_cases h : i = x <;> cases hs : s i <;> simp [h]

def star (e : Edge L) := decide ((e.1 = x ∧ e.2 ≠ x) ∨ (e.1 ≠ x ∧ e.2 = x))

private theorem flip_bond (s : Spin L) (e : Edge L) :
    bond (flip x s) e = if star x e then -bond s e else bond s e := by
  simp only [bond, flip_sign, star, decide_eq_true_eq]
  by_cases h : e.1 = x <;> by_cases h' : e.2 = x <;> simp [h, h']

theorem corr_odd (h : x ≠ y) (g : Input L) :
    corr c x y (fun e => if star x e then -g e else g e) = -corr c x y g := by
  let g' (e : Edge L) := if star x e then -g e else g e
  have hr (s : Spin L) : raw c g' (invol x s) = raw c g s := by
    unfold raw
    apply congrArg exp
    refine Finset.sum_congr rfl fun e _ => ?_
    change c e * g' e * bond (flip x s) e = _
    rw [flip_bond]
    unfold g'
    split <;> ring
  have ht : total c g' = total c g := by
    unfold total
    rw [← Equiv.sum_comp (invol x) (raw c g')]
    simp only [hr]
  have hw (s : Spin L) : gibbs c g' (invol x s) = gibbs c g s := by
    rw [gibbs, gibbs, ht, hr]
  change corr c x y g' = _
  unfold corr Covariance.mean
  rw [← Equiv.sum_comp (invol x) (fun s => gibbs c g' s * bond s (x,y)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hw]
  change gibbs c g s * bond (flip x s) (x,y) = _
  simp [flip_bond, star, h.symm]

def grad (g : Input L) (e : Edge L) :=
  c e * (Covariance.mean (gibbs c g) (fun s => bond s (x,y) * bond s e) -
    corr c x y g * corr c e.1 e.2 g)

theorem grad_cont : Continuous (grad c x y) := by
  have := gibbs_cont c
  have := corr_cont c
  unfold grad Covariance.mean
  fun_prop

theorem grad_diff (z : ℝ → Input L) (t : ℝ) (v : Input L)
    (hz : ∀ e, HasDerivAt (fun b => z b e) (v e) t) :
    HasDerivAt (fun b => corr c x y (z b)) (∑ e, grad c x y (z t) e * v e) t := by
  let d (s : Spin L) := ∑ e, c e * v e * bond s e
  let f (s : Spin L) := bond s (x,y)
  have hr (s : Spin L) : HasDerivAt (fun b => raw c (z b) s)
      (raw c (z t) s * d s) t :=
    (HasDerivAt.fun_sum (fun e _ => ((hz e).const_mul (c e)).mul_const (bond s e))).exp
  have he (b : ℝ) (r : Spin L → ℝ) : Covariance.mean (gibbs c (z b)) r =
      Covariance.mean (raw c (z b)) r / total c (z b) := by
    unfold Covariance.mean
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun s _ => by unfold gibbs; ring
  have hd : HasDerivAt (fun b => total c (z b)) (Covariance.mean (raw c (z t)) d) t :=
    HasDerivAt.fun_sum fun i _ => hr i
  have hn : HasDerivAt (fun b => Covariance.mean (raw c (z b)) f)
      (Covariance.mean (raw c (z t)) (fun s => f s * d s)) t :=
    HasDerivAt.fun_sum fun i _ => ((hr i).mul_const (f i)).congr_deriv (by ring)
  have hc : HasDerivAt (fun b => Covariance.mean (gibbs c (z b)) f)
      (Covariance.cov (gibbs c (z t)) f d) t := by
    have h0 := (total_pos c (z t)).ne'
    simp only [Covariance.cov, he]
    exact (hn.div hd h0).congr_deriv (by field_simp)
  refine hc.congr_deriv ?_
  change Covariance.mean (gibbs c (z t)) (fun s => f s * d s) -
    corr c x y (z t) * Covariance.mean (gibbs c (z t)) d = _
  simp only [grad, mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · simp only [Covariance.mean, d, f, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · generalize corr c x y (z t) = r
    simp only [corr, Covariance.mean, d, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem grad_edge (g : Input L) (e : Edge L) (j : Fin L)
    (he : e = (x,j) ∨ e = (j,x)) :
    grad c x y g e ^ 2 ≤ 2 * c e ^ 2 * (corr c j y g ^ 2 + corr c x y g ^ 2) := by
  have h (s : Spin L) : bond s (x,y) * bond s e = bond s (j,y) := by
    have hs : sign s x ^ 2 = 1 := by rw [← sq_abs, abs_sign, one_pow]
    rcases he with rfl | rfl <;> simp only [bond] <;>
      linear_combination (sign s y * sign s j) * hs
  unfold grad
  simp_rw [h]
  change (c e * (corr c j y g - corr c x y g * corr c e.1 e.2 g)) ^ 2 ≤ _
  have hs := pow_le_one₀ (abs_nonneg _) (corr_abs c e.1 e.2 g) (n := 2)
  rw [sq_abs] at hs
  rw [mul_pow, mul_comm 2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  nlinarith [sq_nonneg (corr c j y g + corr c x y g * corr c e.1 e.2 g),
    mul_le_mul_of_nonneg_left hs (sq_nonneg (corr c x y g))]

def restricted (g : Input L) :=
  ∑ e : Edge L, if star x e then grad c x y g e ^ 2 else 0

def upper (g : Input L) :=
  ∑ j, 2 * weight c x j * (corr c j y g ^ 2 + corr c x y g ^ 2)

theorem restricted_le (g : Input L) : restricted c x y g ≤ upper c x y g := by
  let t (i j : Fin L) (k : Fin L) :=
    2 * c (i,j) ^ 2 * (corr c k y g ^ 2 + corr c x y g ^ 2)
  have hp (i j k) : 0 ≤ t i j k := by unfold t; positivity
  unfold restricted
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ i, ∑ j, ((if i = x then t i j j else 0) +
                    (if j = x then t i j i else 0)) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hi : i = x <;> by_cases hj : j = x
      · subst i j
        simpa [star] using add_nonneg (hp x x x) (hp x x x)
      · subst i
        simpa [star, hj, t] using grad_edge c x y g (x,j) j (Or.inl rfl)
      · subst j
        simpa [star, hi, t] using grad_edge c x y g (i,x) i (Or.inr rfl)
      · simp [star, hi, hj]
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by unfold t weight; ring

theorem upper_int : Integrable (upper c x y) (std (Edge L)) :=
  integrable_finsetSum _ fun j _ =>
    ((corr_sq_int c j y).add (corr_sq_int c x y)).const_mul _

theorem restricted_int : Integrable (restricted c x y) (std (Edge L)) := by
  have hm : Continuous (restricted c x y) := by
    have := grad_cont c x y
    unfold restricted
    refine continuous_finsetSum _ fun e _ => ?_
    split <;> fun_prop
  refine (upper_int c x y).mono' hm.aestronglyMeasurable (ae_of_all _ fun g => ?_)
  have hn : 0 ≤ restricted c x y g :=
    Finset.sum_nonneg fun _ _ => by split <;> positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hn]
  exact restricted_le c x y g

/-- A recursion for the squared correlations using the incident variances. -/
theorem square_rec :
    square c x y ≤ (if x = y then 1 else 0) +
      8 * ∑ j, weight c x j * (square c j y + square c x y) := by
  by_cases h : x = y
  · rw [ite_eq_left h]
    refine le_trans (b := 1) ?_ (le_add_of_nonneg_right ?_)
    · have ht (g : Input L) : corr c x y g ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (corr_abs c x y g)
      exact (integral_mono (corr_sq_int c x y) (integrable_const 1) ht).trans (by simp)
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ =>
        mul_nonneg (weight_nn c x j) (add_nonneg (square_nonneg c j y) (square_nonneg c x y)))
  rw [ite_eq_right h, zero_add]
  have ho := gaussian_odd (star x) (corr c x y) (grad c x y) (corr_sq_int c x y)
    (grad_cont c x y) (restricted_int c x y) (grad_diff c x y) (corr_odd c x y h)
  have hu := integral_mono (restricted_int c x y) (upper_int c x y) (restricted_le c x y)
  refine ho.trans ((mul_le_mul_of_nonneg_left hu (by norm_num)).trans ?_)
  unfold upper
  have hh (j : Fin L) : Integrable (fun g =>
      2 * weight c x j * (corr c j y g ^ 2 + corr c x y g ^ 2)) (std (Edge L)) :=
    ((corr_sq_int c j y).add (corr_sq_int c x y)).const_mul _
  rw [integral_finsetSum _ (fun j _ => hh j), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [integral_const_mul, integral_add (corr_sq_int c j y) (corr_sq_int c x y)]
  unfold square
  exact le_of_eq (by ring)

/-- A volume-independent susceptibility bound. -/
theorem susceptibility (h : ∀ i, ∑ j, weight c i j ≤ 1 / 32) :
    ∑ i, square c i y ≤ 2 := by
  let S := ∑ i, square c i y
  have hr : ∑ i, ∑ j, weight c i j * square c i y ≤ 1/32 * S := by
    unfold S
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h i) (square_nonneg c i y)
  have hc : ∑ i, ∑ j, weight c i j * square c j y ≤ 1/32 * S := by
    rw [Finset.sum_comm]
    have he (i j : Fin L) : weight c i j = weight c j i := add_comm _ _
    refine le_trans (le_of_eq ?_) hr
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [he j i]
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => square_rec c i y)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at hu
  unfold S at hr hc
  linarith

private theorem overlap_sq (z : Spin L × Spin L) :
    overlap z ^ 2 = (∑ e : Edge L, bond z.1 e * bond z.2 e) / (L : ℝ)^2 := by
  have he : (∑ i : Fin L, site z i) = ∑ i ∈ Finset.Ico 0 (0+L), site z i := by
    rw [Fin.sum_univ_eq_sum_range (site z)]
    simp
  rw [overlap, ChainOrder.meanOn, ← he, div_pow, sq (∑ i : Fin L, site z i),
    Finset.sum_mul, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [site, bond]; ring

theorem pair_at (g : Input L) :
    pair (tilt (fun _ => 1) bond 1 (diag c g)) (fun z => overlap z ^ 2) =
      (∑ e : Edge L, corr c e.1 e.2 g ^ 2) / (L : ℝ)^2 := by
  rw [← gibbs_eq]
  unfold pair Covariance.mean
  simp only [overlap_sq, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type, corr, Covariance.mean, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [Covariance.base]; ring

/-- Arbitrary finite graph in ordered-pair coordinates, with no external
field and a uniform prior. -/
theorem graph (hL : 0 < L) (h : ∀ i, ∑ j, weight c i j ≤ 1 / 32) :
    annealed (fun _ => 1) bond c (fun z => overlap z ^ 2) ≤ 2 / (L : ℝ) := by
  unfold annealed
  simp_rw [pair_at]
  rw [integral_div, integral_finsetSum _ (fun e _ => corr_sq_int c e.1 e.2)]
  change (∑ e : Edge L, square c e.1 e.2) / (L : ℝ)^2 ≤ _
  have hpos : (0 : ℝ) < L := by exact_mod_cast hL
  rw [Fintype.sum_prod_type, Finset.sum_comm, div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum fun i _ => susceptibility c i h).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by field_simp)

end Hot
end
end SpinChain

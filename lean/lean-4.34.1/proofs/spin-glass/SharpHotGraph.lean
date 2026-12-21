module

public import SharpHotOdd
public import HighTemperature
@[expose] public section

/-! # High-temperature bounds with the sharp recursion constant -/

namespace SharpHot
open MeasureTheory SpinChain SpinChain.Hot GaussianFloor FiniteField
noncomputable section
variable {L : ℕ} (c : Input L) (x y : Fin L) {η : ℝ}

theorem diagonal : square c y y = 1 := by
  have hh (s : Spin L) : bond s (y,y) = 1 := by
    change sign s y * sign s y = 1
    rw [← sq, ← sq_abs, abs_sign, one_pow]
  have he (g : Input L) : corr c y y g = 1 := by
    simp only [corr, Covariance.mean, hh, mul_one, gibbs_total]
  simp [square, he]

theorem restricted_bound (hη : η < 1/4) (hw : ∑ j, weight c x j ≤ η) (g : Input L) :
    restricted c x y g ≤ 1 := by
  have h (i : Fin L) : corr c i y g ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (corr_abs c i y g)
  refine (restricted_le c x y g).trans ?_
  calc
    _ ≤ ∑ j, 4*weight c x j := Finset.sum_le_sum fun j _ => by
      refine (mul_le_mul_of_nonneg_left (add_le_add (h j) (h x))
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (weight_nn c x j))).trans ?_
      exact le_of_eq (by ring)
    _ ≤ 1 := by rw [← Finset.mul_sum]; linarith

theorem square_step (hη : η < 1/4) (hw : ∑ j, weight c x j ≤ η) :
    square c x y ≤ (if x = y then 1 else 0) + 2 * (∑ j, weight c x j * square c j y) +
      2*η * (square c x y - (if x = y then 1 else 0)) := by
  by_cases h : x = y
  · subst x
    rw [diagonal, ite_eq_left rfl, sub_self, mul_zero, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun j _ => mul_nonneg (weight_nn c y j) (square_nonneg c j y)))
  rw [ite_eq_right h, zero_add, sub_zero]
  have ho := gaussian_odd (star x) (corr c x y) (Hot.grad c x y) (corr_cont c x y)
    (corr_abs c x y) (restricted_bound c x y hη hw) (corr_sq_int c x y)
    (grad_cont c x y) (restricted_int c x y) (grad_diff c x y) (corr_odd c x y h)
  have hu := integral_mono (restricted_int c x y) (upper_int c x y) (restricted_le c x y)
  refine ho.trans (hu.trans ?_)
  have hh (j : Fin L) : Integrable (fun g =>
      2 * weight c x j * (corr c j y g ^ 2 + corr c x y g ^ 2)) (std (Edge L)) :=
    ((corr_sq_int c j y).add (corr_sq_int c x y)).const_mul _
  calc
    _ = 2 * (∑ j, weight c x j * square c j y) +
        2 * (∑ j, weight c x j) * square c x y := by
      unfold upper
      rw [integral_finsetSum _ (fun j _ => hh j), Finset.mul_sum, Finset.mul_sum,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, integral_add (corr_sq_int c j y) (corr_sq_int c x y)]
      unfold square
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hw (by norm_num)) (square_nonneg c x y))

theorem susceptibility (hη : η < 1/4) (h : ∀ i, ∑ j, weight c i j ≤ η) :
    ∑ i, square c i y ≤ (1-2*η)/(1-4*η) := by
  have hc : ∑ i, ∑ j, weight c i j * square c j y ≤ η * ∑ j, square c j y := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have he (i : Fin L) : weight c i j = weight c j i := add_comm _ _
    rw [← Finset.sum_mul]
    simp_rw [he]
    exact mul_le_mul_of_nonneg_right (h j) (square_nonneg c j y)
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => square_step c i y hη (h i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hu
  rw [le_div_iff₀ (by linarith : 0 < 1-4*η)]
  linarith

theorem graph (hL : 0 < L) (hη : η < 1/4) (h : ∀ i, ∑ j, weight c i j ≤ η) :
    annealed (fun _ => 1) bond c (fun z => overlap z ^ 2) ≤ (1-2*η)/((1-4*η)*L) := by
  unfold annealed
  simp_rw [pair_at]
  rw [integral_div, integral_finsetSum _ (fun e _ => corr_sq_int c e.1 e.2)]
  change (∑ e : Edge L, square c e.1 e.2) / (L : ℝ)^2 ≤ _
  have hpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hp : 0 < 1-4*η := by linarith
  rw [Fintype.sum_prod_type, Finset.sum_comm, div_le_iff₀ (by positivity)]
  refine (Finset.sum_le_sum fun i _ => susceptibility c i hη h).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_eq (by field_simp)

end
end SharpHot

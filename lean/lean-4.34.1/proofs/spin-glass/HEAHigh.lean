module

public import HEAGaussian
public import HighTemperature
@[expose] public section

/-!
# Summing the variances at a fixed site
-/

namespace HEA
open SpinChain Real
noncomputable section

variable {n : ℕ}

private def group (i : Fin (size n)) (k : ℕ) :=
  Finset.univ.filter (fun j : Fin (size n) => i.val / size k = j.val / size k)

private theorem group_card (i : Fin (size n)) (k : ℕ) :
    (group i k).card ≤ size k := by
  let f := fun j : Fin (size n) => j.val % size k
  have hm : Set.MapsTo f (group i k) (Finset.range (size k)) :=
    fun j _ => Finset.mem_range.mpr (Nat.mod_lt j.val (size_pos k))
  have hi : Set.InjOn f (group i k) := by
    intro x hx y hy he
    apply Fin.ext
    have hd := (Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2
    have hk := Nat.mod_add_div x.val (size k)
    change x.val % size k = y.val % size k at he
    rw [he, hd, Nat.mod_add_div] at hk
    exact hk.symm
  exact (Finset.card_le_card_of_injOn f hm hi).trans_eq (Finset.card_range _)

private theorem level_row (β σ : ℝ) (i : Fin (size n)) (k : Fin n) :
    ∑ j, (layer β σ (i,j) k ^ 2 + layer β σ (j,i) k ^ 2) ≤
      ((size (k.val+1):ℝ)-1) * step β σ (k.val+1)^2 := by
  let m := k.val + 1
  have hi : i ∈ group i m := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have he (j : Fin (size n)) :
      layer β σ (i,j) k ^ 2 + layer β σ (j,i) k ^ 2 =
      if j ∈ (group i m).erase i then step β σ m ^ 2 else 0 := by
    have h : (j.val / size m = i.val / size m) ↔
        (i.val / size m = j.val / size m) := eq_comm
    rcases lt_trichotomy i j with h'|h'|h'
    · simp [layer, group, m, h', h'.ne', not_lt.mpr h'.le, ite_pow]
    · subst j; simp [layer]
    · simp [layer, group, ← show m = k.val+1 from rfl, h, h', h'.ne, not_lt.mpr h'.le, ite_pow]
  simp_rw [he]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.card_pos.mpr ⟨_,hi⟩),
    Nat.cast_one]
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub (by exact_mod_cast group_card i m) le_rfl) (sq_nonneg _)

theorem row_bound (β σ : ℝ) (i : Fin (size n)) :
    ∑ j, Hot.weight (amp β σ) i j ≤
      ∑ k : Fin n, ((size (k.val+1):ℝ)-1) * step β σ (k.val+1)^2 := by
  simp only [Hot.weight, amp_sq, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun k _ => level_row _ _ i k

theorem step_bound (β σ : ℝ) (k : ℕ) :
    ((size k:ℝ)-1) * step β σ k ^ 2 ≤ β ^ 2 * ((2 : ℝ)^(1-2*σ))^k := by
  have h : (0:ℝ) < (size k : ℝ) := by exact_mod_cast size_pos k
  refine (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (sq_nonneg _)).trans_eq ?_
  unfold step
  rw [mul_pow, ← rpow_mul_natCast h.le, mul_left_comm]
  have he : (size k:ℝ) * (size k:ℝ)^(-σ * (2:ℕ)) = ((2 : ℝ)^(1-2*σ))^k := by
    rw [show -σ * ((2:ℕ):ℝ) = -(2*σ) by push_cast; ring,
      ← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_comm (1-2*σ),
      rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
    simp only [size, Nat.cast_pow, Nat.cast_ofNat]
    rw [rpow_sub (by positivity), rpow_one, rpow_neg (by positivity), div_eq_mul_inv]
  rw [he]

theorem high_temperature {σ : ℝ} (hσ : 1/2 < σ) :
    ∃ b : ℝ, 0 < b ∧ ∀ β : ℝ, |β| ≤ b → ∀ n : ℕ,
      expect β σ n (fun z => overlap z ^ 2) ≤ 2 / (2:ℝ)^n := by
  let r := (2:ℝ)^(1-2*σ)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨√((1-r)/32), by positivity, ?_⟩
  intro β hb n
  rw [reduction, show (2:ℝ)^n = (size n:ℝ) by simp [size]]
  apply Hot.graph _ (size_pos n)
  intro i
  refine (row_bound β σ i).trans ?_
  apply (Finset.sum_le_sum (fun k _ => step_bound β σ (k.val+1))).trans
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => r^(k+1))]
  have hg := summable_geometric_of_lt_one hr.le hr'
  have hu : ∑ k ∈ Finset.range n, r^(k+1) ≤ (1-r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr.le hr']
    refine le_trans ?_ (hg.sum_le_tsum (Finset.range n) fun _ _ => by positivity)
    exact Finset.sum_le_sum fun k _ => pow_le_pow_of_le_one hr.le hr'.le (by omega)
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg β)).trans ?_
  rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
  have hh := pow_le_pow_left₀ (abs_nonneg β) hb 2
  rw [sq_abs, sq_sqrt (by positivity)] at hh
  linarith

end
end HEA

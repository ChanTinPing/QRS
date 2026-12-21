module

public import Response.SATSign.IntInterpolation
public import Response.SATModel.Certified
@[expose] public section
namespace Response.SATSign
open Finset Polynomial Response.ER

theorem mellin_plain_nat (ρ : Law) (h : ℕ) :
    mellinDerivative ρ 0 (h:ℝ) = lawMoment ρ h := by
  unfold mellinDerivative lawMoment
  simp only [mellinKernel,pow_zero,mul_one,Real.rpow_natCast]

theorem mellin_plain_six {a c : ℝ} (b : ℕ) (ha : (b:ℝ) < a) (ρ : Law)
    (x : Fin 7 → ℝ) (hx : StrictMono x) (t : Fin 7) (hxI : ∀ i, x i ∈ Set.Icc a c) :
    |mellinDerivative ρ 0 (x t) -
      (Lagrange.interpolate (univ.erase t) x (fun i => mellinDerivative ρ 0 (x i))).eval (x t)| ≤
      lawMoment ρ b * ((6/(a-b))*Real.exp (-1))^6/720 *
      |∏ i ∈ univ.erase t, (x t-x i)| := by
  have h := mellin_interpolate (b := (b:ℝ)) (Nat.cast_nonneg _) ha ρ 6 (by decide) x hx t hxI
  rw [mellin_plain_nat, show ((6:ℕ).factorial:ℝ) = 720 by norm_num [Nat.factorial]] at h
  exact h

theorem intNode_L_one (a b : ℕ) (hab : b<a) (ρ : Law)
    (x : Fin 7 → ℤ) (hx : StrictMono x) (t : Fin 7) (hxI : ∀ i, (a:ℤ) ≤ x i)
    (hxN : ∀ i, 0 ≤ x i) :
    |mellinDerivative ρ 0 (x t:ℝ) -
        ∑ i ∈ univ.erase t, (lawMoment ρ (x i).toNat) * (intNodeWeight 6 x t i:ℝ)| ≤
      (lawMoment ρ b) * (intNodeRemainder 6 x t a b:ℝ) := by
  let y : Fin 7 → ℝ := fun i => x i
  have hy : StrictMono y := fun i j hij => by
    change ((x i:ℤ):ℝ) < (x j:ℤ)
    exact_mod_cast hx hij
  have hI (i) : y i ∈ Set.Icc (a:ℝ) (y (Fin.last 6)) := by
    constructor
    · change (a:ℝ) ≤ ((x i:ℤ):ℝ)
      exact_mod_cast hxI i
    · exact hy.monotone (Fin.le_last i)
  have hw (i) : mellinDerivative ρ 0 (y i) = (lawMoment ρ (x i).toNat) := by
    rw [show y i = ((x i).toNat:ℝ) by
      change ((x i:ℤ):ℝ) = ((x i).toNat:ℝ)
      exact_mod_cast (Int.toNat_of_nonneg (hxN i)).symm, mellin_plain_nat]
  have h := mellin_plain_six (a := (a:ℝ)) b (by exact_mod_cast hab) ρ y hy t hI
  rw [interpolate_value] at h
  simp_rw [hw] at h
  have hw' (i) : (intNodeWeight 6 x t i:ℝ) = ∏ j ∈ (univ.erase t).erase i, (y t-y j)/(y i-y j) := by
    simp [intNodeWeight,y]
  simp_rw [hw'] 
  rw [show mellinDerivative ρ 0 (x t:ℝ) = (lawMoment ρ (x t).toNat) from hw t]
  refine h.trans ?_
  unfold intNodeRemainder
  push_cast
  rw [show (6:ℕ).factorial=720 by decide]
  change _ ≤ (lawMoment ρ b) * (((6/((eLowerQ:ℝ)*((a:ℝ)-b)))^6/720) *
    |∏ i ∈ univ.erase t, (y t-y i)|)
  have hnb : (0:ℝ) < (a:ℝ)-b := sub_pos.mpr (by exact_mod_cast hab)
  have hEL : (0:ℝ) < (eLowerQ:ℝ) := by norm_num [eLowerQ]
  have he : (eLowerQ:ℝ) ≤ Real.exp 1 := by
    have he' := e_rational_lower.le
    simpa [eLowerQ] using he'
  have heq : (6:ℝ)/((a:ℝ)-b)*Real.exp (-1) = 6/(Real.exp 1*((a:ℝ)-b)) := by
    rw [Real.exp_neg]
    field_simp [ne_of_gt hnb,ne_of_gt (Real.exp_pos 1)]
  have hp : (6:ℝ)/((a:ℝ)-b)*Real.exp (-1) ≤ 6/((eLowerQ:ℝ)*((a:ℝ)-b)) := by
    rw [heq]
    exact div_le_div_of_nonneg_left (show (0:ℝ) ≤ 6 by norm_num) (mul_pos hEL hnb)
      (mul_le_mul_of_nonneg_right he hnb.le)
  have hp₆ := pow_le_pow_left₀ (show (0:ℝ) ≤ 6/((a:ℝ)-b)*Real.exp (-1) from by positivity) hp 6
  rw [mul_div_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hp₆ (by norm_num)) (abs_nonneg _)) (Response.SATModel.moment_mem ρ b).1

end Response.SATSign


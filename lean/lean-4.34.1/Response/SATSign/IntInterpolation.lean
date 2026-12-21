module

public import Response.SATSign.MellinInterpolation
public import Response.SATSign.MeshBase
@[expose] public section

namespace Response.SATSign
open Finset Polynomial Response.ER

def intNodeWeight (n : ℕ) (x : Fin (n+1) → ℤ) (t i : Fin (n+1)) : ℚ :=
  ∏ j ∈ (univ.erase t).erase i, ((x t-x j:ℤ):ℚ)/((x i-x j:ℤ):ℚ)

def eLowerQ : ℚ := 27182818284590/10^13

def intNodeRemainder (n : ℕ) (x : Fin (n+1) → ℤ) (t : Fin (n+1)) (a b : ℤ) : ℚ :=
  (((n:ℚ)/(eLowerQ*(a-b)))^n/(n.factorial:ℚ)) *
    |∏ i ∈ univ.erase t, ((x t-x i:ℤ):ℚ)|

theorem interpolate_value {ι F : Type*} [DecidableEq ι] [Field F] (S : Finset ι)
    (x f : ι → F) (y : F) :
    (Lagrange.interpolate S x f).eval y =
      ∑ i ∈ S, f i * ∏ j ∈ S.erase i, (y-x j)/(x i-x j) := by
  simp only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C]
  apply sum_congr rfl
  intro i _
  congr 1
  rw [Lagrange.basis,eval_prod]
  simp [Lagrange.basisDivisor,div_eq_mul_inv,mul_comm]

/-- Integer node weights are exact rational numbers; the only inflation in this
theorem replaces Euler's number by a downward-rounded rational. -/
theorem intNode_mellin_six (a b : ℕ) (hab : b<a) (ρ : Law)
    (x : Fin 7 → ℤ) (hx : StrictMono x) (t : Fin 7) (hxI : ∀ i, (a:ℤ) ≤ x i)
    (hxN : ∀ i, 0 ≤ x i) :
    |pairMellin ρ (x t:ℝ) -
        ∑ i ∈ univ.erase t, (lawMoment ρ (x i).toNat)^2 * (intNodeWeight 6 x t i:ℝ)| ≤
      (lawMoment ρ b)^2 * (intNodeRemainder 6 x t a b:ℝ) := by
  let y : Fin 7 → ℝ := fun i => x i
  have hy : StrictMono y := fun i j hij => by
    change ((x i:ℤ):ℝ) < (x j:ℤ)
    exact_mod_cast hx hij
  have hI (i) : y i ∈ Set.Icc (a:ℝ) (y (Fin.last 6)) := by
    constructor
    · change (a:ℝ) ≤ ((x i:ℤ):ℝ)
      exact_mod_cast hxI i
    · exact hy.monotone (Fin.le_last i)
  have hw (i) : pairMellin ρ (y i) = (lawMoment ρ (x i).toNat)^2 := by
    rw [show y i = ((x i).toNat:ℝ) by
      change ((x i:ℤ):ℝ) = ((x i).toNat:ℝ)
      exact_mod_cast (Int.toNat_of_nonneg (hxN i)).symm, pairMellin_nat]
  have h := pairMellin_six (a := (a:ℝ)) b (by exact_mod_cast hab) ρ y hy t hI
  rw [interpolate_value] at h
  simp_rw [hw] at h
  have hw' (i) : (intNodeWeight 6 x t i:ℝ) = ∏ j ∈ (univ.erase t).erase i, (y t-y j)/(y i-y j) := by
    simp [intNodeWeight,y]
  simp_rw [hw'] 
  rw [show pairMellin ρ (x t:ℝ) = (lawMoment ρ (x t).toNat)^2 from hw t]
  refine h.trans ?_
  unfold intNodeRemainder
  push_cast
  rw [show (6:ℕ).factorial=720 by decide]
  change _ ≤ (lawMoment ρ b)^2 * (((6/((eLowerQ:ℝ)*((a:ℝ)-b)))^6/720) *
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
    (div_le_div_of_nonneg_right hp₆ (by norm_num)) (abs_nonneg _)) (sq_nonneg _) 

end Response.SATSign

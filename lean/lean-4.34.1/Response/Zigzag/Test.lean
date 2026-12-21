module

public import Response.Zigzag.Ceiling
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Test

def q (x : ℝ) := 1/(1+x^2)
def p (x : ℝ) := x/(1+x^2)

theorem p_le (x : ℝ) : |p x| ≤ 1 := by
  rw [p,abs_div,abs_of_pos (by positivity : 0 < 1+x^2), div_le_iff₀ (by positivity)]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x+1)], by nlinarith [sq_nonneg (x-1)]⟩

theorem q_le (x : ℝ) : |q x| ≤ 1 := by
  rw [q,abs_of_pos (by positivity : 0 < 1/(1+x^2)), div_le_iff₀ (by positivity)]
  nlinarith

theorem lip_p (x y : ℝ) : |p x - p y| ≤ |x-y| := by
  have he : p x - p y = (x-y) * ((1-x*y)/((1+x^2)*(1+y^2))) := by
    unfold p;field_simp;ring
  rw [he,abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [abs_div, abs_of_pos (by positivity : 0 < (1+x^2)*(1+y^2)),div_le_one (by positivity)]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x-y),sq_nonneg (x*y)],
    by nlinarith [sq_nonneg (x+y),sq_nonneg (x*y)]⟩

theorem lip_q (x y : ℝ) : |q x - q y| ≤ 2*|x-y| := by
  have he : q x - q y = (y-x)*(p x*q y+q x*p y) := by
    unfold q p;field_simp;ring
  rw [he,abs_mul,abs_sub_comm,mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul (p_le _) (q_le _) (abs_nonneg _) zero_le_one)
    (mul_le_mul (q_le _) (p_le _) (abs_nonneg _) zero_le_one)).trans (by norm_num)
end Test

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Test

def value (c W x : ℝ) := 1 - q ((x-c)/W)
def deriv (c W x : ℝ) := 2/W * (p ((x-c)/W)*q ((x-c)/W))

theorem has (c W x : ℝ) : HasDerivAt (value c W) (deriv c W x) x := by
  have hh := ((((hasDerivAt_id' x).sub_const c).div_const W).pow 2).const_add 1
  have hp := ((hh.inv (by dsimp;positivity)).const_sub 1)
  unfold value deriv q p
  simp only [one_div]
  convert hp using 1
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply,div_eq_mul_inv,← inv_pow]
  ring

theorem bound (c W x : ℝ) (hw : 0 < W) : |deriv c W x| ≤ 2/W := by
  rw [deriv,abs_mul,abs_of_pos (by positivity : 0 < 2/W),abs_mul]
  apply mul_le_of_le_one_right (by positivity)
  exact (mul_le_mul (p_le _) (q_le _) (abs_nonneg _) zero_le_one).trans (by norm_num)

theorem product (x y : ℝ) : |p x*q x - p y*q y| ≤ 3*|x-y| := by
  rw [show p x*q x - p y*q y = p x*(q x-q y)+(p x-p y)*q y by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul (p_le _) (lip_q x y) (abs_nonneg _) zero_le_one)
    (mul_le_mul (lip_p x y) (q_le _) (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)

theorem lip (c W : ℝ) (hw : 0 < W) (x y : ℝ) :
    |deriv c W x - deriv c W y| ≤ 6/W^2 * |x-y| := by
  rw [deriv,deriv,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2/W)]
  apply (mul_le_mul_of_nonneg_left (product _ _) (by positivity : 0 ≤ 2/W)).trans_eq
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hw]
  ring
end Test

end Response.Zigzag.Replica
end

open Finset Real Filter
open scoped Classical Topology
noncomputable section

namespace Response.Zigzag.Replica
variable {I A : Type} [Fintype I] [Fintype A]

namespace Test
variable {n b : ℕ} {K c W : ℝ}

theorem nn (c W x : ℝ) : 0 ≤ value c W x :=
  sub_nonneg.mpr (le_trans (le_abs_self _) (q_le _))

theorem one (c W x : ℝ) : value c W x ≤ 1 := by
  apply sub_le_self
  unfold q
  positivity

theorem sq (c W x : ℝ) : value c W x ≤ (x-c)^2 / W^2 := by
  rw [← div_pow]
  unfold value q
  generalize (x-c)/W = y
  rw [sub_le_comm, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (y^2)]

theorem far (h : 0 < W) {x : ℝ} (hx : W ≤ |x-c|) : 1 ≤ 2*value c W x := by
  have he : 1 ≤ |(x-c)/W| := by rw [abs_div,abs_of_pos h,one_le_div h];exact hx
  have ht := pow_le_pow_left₀ zero_le_one he 2
  rw [sq_abs,one_pow] at ht
  have hh : q ((x-c)/W) ≤ 1/2 := by rw [q,div_le_div_iff₀ (by positivity) (by norm_num)];linarith
  unfold value
  linarith

def outside (n b : ℕ) (K c W : ℝ) := univ.filter (fun G : Graph n => W ≤ |Tilt.F b K G - c|)

theorem graph (h : Tilt.Bracket n b K) (hw : 0 < W) (c : ℝ)
    (hd : ∀ D : ℝ, 0 ≤ D → (cand n b).price univ (fun _ _ => D) ≤
      Fintype.card (Graph n) * total n b * D / 2) :
    fraction (outside n b K c W) ≤
      2 * (cand n b).iid univ (value c W ∘ Zigzag.value (Tilt.weight K)) +
      total n b * (ceiling n b)^2 * (2/W+6/W^2) := by
  have hh := graph_compare h hd (has c W) (fun x => bound c W x hw) (lip c W hw) (by positivity)
  have he : ((outside n b K c W).card:ℝ) ≤
      2 * (cand n b).actual univ (value c W ∘ Zigzag.value (Tilt.weight K)) := by
    have hu := sum_le_sum (s := outside n b K c W) (fun G hG => far hw (mem_filter.mp hG).2)
    rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at hu
    apply hu.trans
    unfold Palm.actual
    simp only [univ_inter,Function.comp_apply]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => nn _ _ _)
  rw [fraction, div_le_iff₀ (by positivity)]
  linarith [(le_abs_self _).trans hh]
end Test

end Response.Zigzag.Replica
end

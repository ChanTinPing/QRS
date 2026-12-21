module

public import Response.Zigzag.Exp
@[expose] public section
open Finset Real
noncomputable section
namespace Response.Zigzag.Tilt
variable {b : ℕ} {y : ℝ}
theorem lower_y (hb : 50 ≤ b) (hg : gap b y ≤ 12) : -48 ≤ log (Z b y) := by
  obtain ⟨i,hi,hp⟩ := high hb hg
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  have h : 2 ≤ b := by omega
  have h1 : p b y (i-1) ≤ 1 := by
    rw [← total h y]
    exact single_le_sum (fun k _ => (p_pos h y k).le) (mem_Ico.mpr ⟨by omega,by omega⟩)
  have he := ratio b (i-1) y
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i),Nat.cast_sub (by omega : 1 ≤ i),
    Nat.cast_one,sub_add_cancel] at he
  have h2 : (1/48:ℝ) * (i * (2:ℝ)^(i-1)) ≤ exp y := by
    apply (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ i * (2:ℝ)^(i-1))).trans
    rw [he]
    exact mul_le_of_le_one_left (exp_pos y).le h1
  have hl' : (1:ℝ) ≤ i * (2:ℝ)^(i-1) := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (show 1 ≤ i by omega)) (one_le_pow₀ (by norm_num))
  have hx : exp y ≤ Z b y := by
    have he : exp y = monomial y 1 := by norm_num [monomial,d,Nat.choose_eq_zero_of_lt]
    rw [he]
    exact single_le_sum (fun k _ => (pos _ k).le) (mem_Ico.mpr ⟨le_rfl,h⟩)
  have hz := log_le_log (show 0 < (1:ℝ)/48 by norm_num)
    (show (1:ℝ)/48 ≤ Z b y by linarith)
  rw [one_div,log_inv] at hz
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<48)]

theorem upper_y (hb : 50 ≤ b) (hg : 2 ≤ gap b y) (hl : gap b y ≤ 12) :
    log (Z b y) ≤ b*(4+2*(b:ℝ))+48 := by
  have h : 2 ≤ b := by omega
  have hp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hx := log_le_log (exp_pos _) (bound_exp hb hg)
  rw [log_exp,log_mul (by positivity) (by positivity),log_mul (by norm_num) hp.ne',log_pow] at hx
  have hy : y ≤ 4+2*(b:ℝ) := by
    linarith [log_le_sub_one_of_pos hp,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) hp.le]
  obtain ⟨i,hi,hp'⟩ := high hb hl
  have hd : (1:ℝ) ≤ d i := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast Nat.factorial_pos i) (one_le_pow₀ (by norm_num))
  have hh := log_le_log (by norm_num : (0:ℝ)<1/48) hp'
  rw [one_div,log_inv,p,monomial,log_div (by have := d_pos i; positivity) (z_pos h y).ne',
    log_div (exp_pos _).ne' (d_pos i).ne',log_exp] at hh
  have hi' : (i:ℝ) ≤ b := by exact_mod_cast (mem_Ico.mp hi).2.le
  linarith [log_nonneg hd,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<48),
    mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg i),
    mul_le_mul_of_nonneg_right hi' (by positivity : 0 ≤ 4+2*(b:ℝ))]
end Response.Zigzag.Tilt

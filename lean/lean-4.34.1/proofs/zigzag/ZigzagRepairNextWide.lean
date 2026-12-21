module

public import ZigzagRepairNextJensen
public import ZigzagRepairNextSecants
@[expose] public section

/-! Uniform absorption of factorial and binomial errors. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

structure Wide (b x : ℝ) : Prop where
  pos : 1 ≤ b
  large : 100000*(1+log b) ≤ b
  room : 16000*b*(1+log x) ≤ x

variable {x y t r h B : ℝ} {P T : Finset (Block n)} {upper : Bool}

theorem Wide.mid_cost (w : Wide B x) (ht : k ≤ n)
    (base : (n:ℝ)*B ≤ 2*x) (used : (k:ℝ)*B ≤ 2*h)
    (hp : 0 ≤ h) (large : x ≤ 16*B*h) :
    log (n.choose k:ℝ) + log x + 1 ≤ 0.002*h := by
  have bp := zero_lt_one.trans_le w.pos
  have lb := log_nonneg w.pos
  have q := log_choose_at ht (inv_pos.mpr bp)
  rw [log_inv,mul_neg,sub_neg_eq_add,←div_eq_mul_inv] at q
  have h₀ : log x + 1 ≤ 0.001*h := by
    apply (mul_le_mul_iff_right₀ bp).mp
    linarith only [w.room,large]
  have n₀ : (n:ℝ) ≤ 32*h := by
    apply (mul_le_mul_iff_left₀ bp).mp
    linarith only [base,large]
  have h₁ : n/B + k*log B ≤ 0.001*h := by
    apply (mul_le_mul_iff_left₀ bp).mp
    rw [add_mul,div_mul_cancel₀ _ bp.ne']
    linarith only [n₀,mul_le_mul_of_nonneg_right used lb,
      mul_le_mul_of_nonneg_left w.large hp,hp,mul_nonneg hp lb]
  linarith only [q,h₀,h₁]

theorem Wide.end_cost (w : Wide B x) (ht : k ≤ n)
    (base : (n:ℝ)*B ≤ 2*x) (left : (k:ℝ)*B ≤ 2*y)
    (xp : 0 < x) (yp : 0 < y) (yx : y ≤ x) (yb : B ≤ 2*y) :
    log (n.choose k:ℝ) + k*log 2 + k*(log x - log (y/B^2)) +
      (B+1)*(y/B^2) + (log y + 1) ≤ 0.001*y*(1-log (y/x)) := by
  have bp := zero_lt_one.trans_le w.pos
  have lb := log_nonneg w.pos
  have lt : log (y/x) ≤ 0 := log_nonpos (by positivity) (by rwa [div_le_one xp])
  have q := log_choose_at ht (div_pos yp xp)
  have e : log x - log (y/B^2) = 2*log B - log (y/x) := by
    rw [log_div yp.ne' (by positivity),log_pow,log_div yp.ne' xp.ne']
    norm_num
    ring
  have ly := log_le_sub_one_of_pos (div_pos yp bp)
  rw [log_div yp.ne' bp.ne'] at ly
  have h₁ : (n:ℝ)*(y/x)*B ≤ 2*y := by
    rw [show (n:ℝ)*(y/x)*B = ((n:ℝ)*B)*(y/x) by ring]
    refine (mul_le_mul_of_nonneg_right base (by positivity : 0 ≤ y/x)).trans_eq ?_
    field_simp
  have h₂ : (B+1)*(y/B^2)*B ≤ 2*y := by
    rw [show (B+1)*(y/B^2)*B = (B+1)*(y/B) by field_simp]
    refine (mul_le_mul_of_nonneg_right (show B+1 ≤ 2*B by linarith only [w.pos]) (by positivity : 0 ≤ y/B)).trans_eq ?_
    field_simp
  have h₃ : (log y + 1)*B ≤ y + 2*y*log B := by
    have s : log y + 1 ≤ y/B + log B := by linarith only [ly]
    refine (mul_le_mul_of_nonneg_right s bp.le).trans ?_
    rw [add_mul,div_mul_cancel₀ _ bp.ne']
    linarith only [mul_le_mul_of_nonneg_right yb lb]
  have big : 100000 ≤ B := by linarith only [w.large,lb]
  have p : (k:ℝ)*log 2*B ≤ 2*y := by
    linarith only [mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith only [log_two_lt_d9])
      (show 0 ≤ (k:ℝ)*B by positivity),left]
  rw [e]
  apply (mul_le_mul_iff_left₀ bp).mp
  linarith only [h₁,h₂,h₃,p,mul_le_mul_of_nonneg_right q bp.le,
    mul_le_mul_of_nonneg_right left lb,mul_le_mul_of_nonneg_right left (neg_nonneg.mpr lt),
    mul_le_mul_of_nonneg_left w.large yp.le,mul_le_mul_of_nonneg_left big
      (mul_nonneg yp.le (neg_nonneg.mpr lt)),yp,mul_nonneg yp.le lb,
    mul_nonneg yp.le (neg_nonneg.mpr lt)]

#print axioms Wide.end_cost
end Witness

end Response.Zigzag.Replica.FibreRepair

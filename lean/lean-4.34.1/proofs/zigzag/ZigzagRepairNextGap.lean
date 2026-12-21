module

public import ZigzagRepairNextWitness
@[expose] public section

/-! Explicit losses for an intersection longer than four fifths of
the cap. A fixed exponential charge controls the omitted row points. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

variable {D : ℝ} {j r g : ℕ}

theorem gap_weight (hj : j ≤ b) :
    (b.choose j:ℝ) ≤ ((257:ℝ)/256)^b * 256^(b-j) := by
  have h : (1:ℝ)^j * (1/256)^(b-j) * b.choose j ≤ (1+1/256:ℝ)^b := by
    rw [add_pow]
    exact single_le_sum (f:=fun i => (1:ℝ)^i*(1/256)^(b-i)*b.choose i)
      (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hj))
  rw [one_pow,one_mul,one_div,inv_pow,inv_mul_eq_div,div_le_iff₀ (by positivity)] at h
  convert h using 2
  norm_num

theorem gap_cost (d : 1 ≤ D) (dyad : (2:ℝ)^b ≤ D^82) :
    ((257:ℝ)/256)^b ≤ D := by
  apply le_of_pow_le_pow_left₀ (by decide : (82:ℕ) ≠ 0) (by linarith)
  rw [← pow_mul,mul_comm,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) (by norm_num : ((257:ℝ)/256)^82 ≤ 2) b).trans dyad

theorem gap_tail (d : 1 ≤ D) (dyad : (2:ℝ)^b ≤ D^82) (hg : 1000*g ≤ b) :
    (256:ℝ)^g ≤ D := by
  apply le_of_pow_le_pow_left₀ (by decide : (82:ℕ) ≠ 0) (by linarith)
  rw [show (256:ℝ) = 2^8 by norm_num,← pow_mul,← pow_mul]
  exact (pow_le_pow_right₀ (by norm_num) (by omega : 8*(g*82) ≤ b)).trans dyad

theorem big_dyadic (d : 1 ≤ D) (hlo : D^79 ≤ (2:ℝ)^b) (hj : 4*b < 5*j) :
    D^63 ≤ (2:ℝ)^j := by
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity)
  refine le_trans ?_ ((pow_le_pow_left₀ (by positivity) hlo 4).trans ?_)
  · rw [← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ d (by norm_num)
  rw [← pow_mul,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem big_rate (hd : (2:ℝ)^10 ≤ D) (hn : (n:ℝ) = D^40)
    (hlo : D^79 ≤ (2:ℝ)^b) (hhi : (2:ℝ)^b ≤ D^82) (hg : 1000*g ≤ b)
    (rlo : 2 ≤ r) (hj : 4*b < 5*j) (hj' : j ≤ b) (size : b ≤ j+r+g) :
    (b.choose j:ℝ) * (n:ℝ)^r / 2^(j*r) ≤ 1/D^42 := by
  have hD : 1 ≤ D := (by norm_num : (1:ℝ) ≤ 2^10).trans hd
  have dp : 0 < D := zero_lt_one.trans_le hD
  have ch : (b.choose j:ℝ) ≤ D^(2+r) := by
    refine (gap_weight hj').trans ?_
    have h : (256:ℝ)^(b-j) ≤ D * D^r := by
      refine le_trans (pow_le_pow_right₀ (by norm_num) (show b-j ≤ g+r by omega)) ?_
      rw [pow_add]
      exact mul_le_mul (gap_tail hD hhi hg)
        (pow_le_pow_left₀ (by norm_num) ((by norm_num : (256:ℝ) ≤ 2^10).trans hd) r)
        (by positivity) dp.le
    refine (mul_le_mul (gap_cost hD hhi) h (by positivity) dp.le).trans_eq ?_
    rw [pow_add,sq,mul_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul,hn,pow_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (big_dyadic hD hlo hj) r)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ch (by positivity))
    (by positivity)).trans ?_
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ hD (by omega)

#print axioms big_rate
end Witness

end Response.Zigzag.Replica.FibreRepair

module

public import ZigzagProfileWidth
@[expose] public section

/-! Work in coordinates measured downward from the cap.  All estimates
are finite, including the exponential moment of the gap. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt

def law (c : ℕ) (y : ℝ) (j : ℕ) := p (c+1) y (c-j)
def rate (c : ℕ) (y : ℝ) := (c:ℝ)*2^c / (2*exp y)
def moment (c : ℕ) (y : ℝ) := ∑ j ∈ range c, (2:ℝ)^j * law c y j
def avg (c : ℕ) (y : ℝ) := ∑ j ∈ range c, (j:ℝ) * law c y j
variable {c j : ℕ} {y : ℝ}

theorem reverse_sum (c : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range c, f (c-j) = ∑ i ∈ Ico 1 (c+1), f i := by
  refine sum_bij' (fun j _ => c-j) (fun i _ => c-i) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals simp only [mem_Ico,mem_range]; intros; omega

theorem law_pos (hc : 1 ≤ c) (y : ℝ) (j : ℕ) : 0 < law c y j :=
  p_pos (by omega : 2 ≤ c+1) y _

theorem law_total (hc : 1 ≤ c) (y : ℝ) : ∑ j ∈ range c, law c y j = 1 := by
  unfold law
  rw [reverse_sum,Tilt.total (by omega)]

theorem avg_eq (hc : 1 ≤ c) (y : ℝ) : avg c y = gap (c+1) y - 1 := by
  rw [gap,← reverse_sum,← law_total hc y,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro j hj
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub (mem_range.mp hj).le]
  unfold law
  ring

theorem recurrence (hj : j < c) (y : ℝ) :
    (2:ℝ)^j * law c y (j+1) * c = rate c y * ((c:ℝ)-j) * law c y j := by
  have h := Tilt.ratio (c+1) (c-(j+1)) y
  rw [show c-(j+1)+1=c-j by omega,Nat.cast_sub hj,Nat.cast_succ] at h
  unfold rate law
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,eq_div_iff (by positivity)]
  have hpow : (2:ℝ)^c = 2^(c-(j+1)) * 2^j * 2 := by
    rw [← pow_add,← pow_succ,show c-(j+1)+j+1=c by omega]
  rw [hpow]
  linear_combination -((2:ℝ)^j * c * 2) * h

theorem ratio_upper (hc : 1 ≤ c) (hj : j < c) (y : ℝ) :
    (2:ℝ)^j * law c y (j+1) ≤ rate c y * law c y j := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < c by positivity)
  rw [recurrence hj]
  have := law_pos hc y j
  have hr : 0 ≤ rate c y := by unfold rate; positivity
  linarith only [show 0 ≤ rate c y * (j:ℝ) * law c y j by positivity]

theorem ratio_lower (hc : 6000 ≤ c) (hj : j ≤ 5) {r : ℝ} (hr : r ≤ rate c y) :
    0.999*r*law c y j ≤ (2:ℝ)^j * law c y (j+1) := by
  have hp := law_pos (by omega : 1 ≤ c) y j
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr
    (by norm_num : (0:ℝ) ≤ 0.999)) hp.le) ?_
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < c by positivity)
  rw [recurrence (by omega)]
  have hr' : 0 ≤ rate c y := by unfold rate; positivity
  have he : 0.999*(c:ℝ) ≤ c-j := by
    linarith [show (6000:ℝ) ≤ c by exact_mod_cast hc,show (j:ℝ) ≤ 5 by exact_mod_cast hj]
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ rate c y * law c y j by positivity)]

#print axioms ratio_lower
end Response.Zigzag.Replica.Profile

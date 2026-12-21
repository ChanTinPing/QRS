module

public import Response.Regular.DotOutsideCoinTail
@[expose] public section

/-! A tiny upward tilt of a fair tape still pays an exponential tail.
This controls the exact denominator after reweighting the dummy transactions. -/

open Finset Real
noncomputable section
namespace Response.Regular.DotOuter

theorem binWeight_total (n : ℕ) (p : ℝ) : ∑ j ∈ range (n+1), binWeight p n j = 1 := by
  have b := add_pow p (1-p) n
  rw [show p+(1-p)=1 by ring,one_pow] at b
  rw [b]
  exact sum_congr rfl fun i _ => by unfold binWeight; ring

theorem binWeight_tilt {n j : ℕ} {p : ℝ} (hj : j ≤ n) (hp : p ∈ Set.Icc (1/2:ℝ) 1) :
    binWeight p n j ≤ (2*p)^n * binWeight (1/2) n j := by
  have pp : 0 ≤ p := by linarith [hp.1]
  have e : ((1/2:ℝ)^j)*((1/2:ℝ)^(n-j)) = (1/2:ℝ)^n := by
    rw [←pow_add, Nat.add_sub_of_le hj]
  have e' : p^j*p^(n-j) = p^n := by rw [←pow_add,Nat.add_sub_of_le hj]
  unfold binWeight
  rw [show (1:ℝ)-(1/2)=1/2 by norm_num]
  calc
    _ ≤ (n.choose j:ℝ)*p^j*p^(n-j) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg pp _))
      exact pow_le_pow_left₀ (sub_nonneg.mpr hp.2) (by linarith [hp.1]) _
    _ = _ := by
      rw [mul_assoc _ _ (p^(n-j)),e']
      rw [mul_assoc (n.choose j:ℝ),e]
      rw [mul_pow]
      calc
        _ = (2:ℝ)^n * (1/2:ℝ)^n * ((n.choose j:ℝ)*p^n) := by
          rw [←mul_pow]
          norm_num
        _ = _ := by ring

theorem tilted_tail (n : ℕ) {p t R : ℝ} (hp : p ∈ Set.Icc (1/2:ℝ) 1) (ht : 0 ≤ t) :
    (∑ j ∈ (range (n+1)).filter (fun j : ℕ => R ≤ 2*(j:ℝ)-n), binWeight p n j) ≤
       exp ((n:ℝ)*(2*p-1) + (n:ℝ)*t^2/2 - t*R) := by
  have pos : 0 ≤ 2*p := by linarith [hp.1]
  have hbound : (2*p)^n ≤ exp ((n:ℝ)*(2*p-1)) := by
    have := hybrid_exp_factor (show 0 ≤ 2*p-1 by linarith [hp.1]) n
    simpa [show 1+(2*p-1)=2*p by ring] using this
  calc
    _ ≤ ∑ j ∈ (range (n+1)).filter (fun j : ℕ => R ≤ 2*(j:ℝ)-n),
        (2*p)^n * binWeight (1/2) n j :=
      sum_le_sum fun j hj => binWeight_tilt (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1)) hp
    _ ≤ (2*p)^n * exp ((n:ℝ)*t^2/2 - t*R) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (fair_tail n R t ht) (pow_nonneg pos _)
    _ ≤ _ := by
      rw [add_sub_assoc,exp_add]
      exact mul_le_mul_of_nonneg_right hbound (exp_pos _).le

#print axioms binWeight_total
#print axioms tilted_tail
end Response.Regular.DotOuter

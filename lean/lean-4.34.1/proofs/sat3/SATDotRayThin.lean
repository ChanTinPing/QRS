module

public import Response.SATSign.StoppingWeights
public import Response.SAT.Fee
@[expose] public section
open Finset Real
noncomputable section
namespace Response.SAT.Reflection.Ray
open SATSign.Schur hiding coeff
open Observation
set_option maxHeartbeats 1200000

variable {p : ℝ}

theorem jensenBin (hp : 0 ≤ p) (hq : p ≤ 1) (f : ℕ → ℝ) (s : ℕ) :
    (binTest p s f)^2 ≤ binTest p s (fun i => (f i)^2) := by
  let m := binTest p s f
  have h := sum_nonneg (s:=range (s+1)) (fun i _ =>
    mul_nonneg (sq_nonneg (f i-m)) (binMass_nonneg hp hq s i))
  have he : (∑ i ∈ range (s+1), (f i-m)^2 * binMass p s i) =
      binTest p s (fun i => (f i)^2) - 2*m * binTest p s f +
        m^2 * binTest p s (fun _ => 1) := by
    simp only [binTest,mul_sum,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [he,binTest_const_one] at h
  unfold m at h
  linarith only [h]

theorem wait_cap (hp : 0 < p) (hq : p ≤ 1) (n k : ℕ) :
    ∑ i ∈ range n, waitMass p k i ≤ 1 :=
  ((waitMass_hasSum hp hq k).summable.sum_le_tsum _ (fun i _ => waitMass_nonneg hp.le hq k i)).trans
    (waitMass_hasSum hp hq k).tsum_eq.le

theorem bin_cut (p : ℝ) (f : ℕ → ℝ) {n i : ℕ} (hi : i < n) :
    binTest p i f = ∑ j ∈ range n, f j * binMass p i j := by
  apply sum_subset (range_mono (Nat.succ_le_of_lt hi))
  intro j _ hj
  rw [mem_range] at hj
  simp [binMass,Nat.choose_eq_zero_of_lt (show i < j by omega)]

theorem right_sum (hp : 0 < p) (hq : p ≤ 1) (n : ℕ) (f : ℕ → ℝ) :
    p * (∑ i ∈ range n, (binTest p i f)^2) ≤ ∑ j ∈ range n, f j^2 := by
  rw [mul_sum]
  have h (i : ℕ) (hi : i ∈ range n) :
      p * (binTest p i f)^2 ≤ ∑ j ∈ range n, f j^2 * waitMass p j i := by
    apply (mul_le_mul_of_nonneg_left (jensenBin hp.le hq f i) hp.le).trans
    rw [bin_cut p _ (mem_range.mp hi),mul_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro j _
    rw [waitMass,mul_left_comm]
  apply (sum_le_sum h).trans
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [←mul_sum]
  exact mul_le_of_le_one_right (sq_nonneg _) (wait_cap hp hq n j)

theorem shift_coeff (p : ℝ) (i j : ℕ) :
    coeff i * binMass p (i+2) (j+2) = p * coeff j * waitMass p j i := by
  have h : (i+2) * ((i+1)*i.choose j) = ((i+2).choose (j+2)*(j+2)) * (j+1) := by
    rw [Nat.add_one_mul_choose_eq i j,←mul_assoc,Nat.add_one_mul_choose_eq (i+1) (j+1)]
  have h' : ((i:ℝ)+2)*((i+1:ℝ)*i.choose j) =
      ((↑((i+2).choose (j+2)):ℝ)*(j+2))*(j+1) := by exact_mod_cast h
  rw [waitMass,binMass,binMass,coeff,coeff,show i+2-(j+2)=i-j by omega,pow_add]
  field_simp
  linear_combination -p^j * p^2 * (1-p)^(i-j) * h'

theorem left_sum (hp : 0 < p) (hq : p ≤ 1) (n : ℕ) (f : ℕ → ℝ)
    (h₀ : f 0 = 0) (h₁ : f 1 = 0) :
    (∑ i ∈ range n, coeff i * (binTest p (i+2) f)^2) ≤
      p * (∑ j ∈ range n, coeff j * f (j+2)^2) := by
  have h (i : ℕ) (hi : i ∈ range n) :
      coeff i * (binTest p (i+2) f)^2 ≤
      ∑ j ∈ range n, (p * (coeff j * f (j+2)^2)) * waitMass p j i := by
    refine (mul_le_mul_of_nonneg_left (jensenBin hp.le hq f (i+2)) (by unfold coeff;positivity)).trans ?_
    rw [bin_cut p _ (Nat.add_lt_add_right (mem_range.mp hi) 2),sum_range_succ',sum_range_succ']
    simp only [h₀,h₁,show (0:ℝ)^2=0 by norm_num,zero_mul,add_zero,mul_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro j _
    rw [mul_left_comm,shift_coeff p i j]
    ring
  apply (sum_le_sum h).trans
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro j _
  rw [←mul_sum]
  exact mul_le_of_le_one_right (by unfold coeff;positivity) (wait_cap hp hq n j)

#print axioms left_sum
end Response.SAT.Reflection.Ray

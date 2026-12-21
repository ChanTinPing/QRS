module

public import ZigzagSparseExtraction
public import Response.Zigzag.Occupancy
@[expose] public section

/-! The large-top-coincidence tail of the sparse high-side sum.
It uses the same finite extraction factor and a signed exponential
moment of the Poisson law. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

theorem topFactorialCorrection_coarse {x k b j : ℕ} (hx : 0 < x) (hk : 0 < k)
    (hxj : 2*(b*j) ≤ x) (hxb : b ≤ x) (hkj : j ≤ k) {r : ℝ} (h : ((b*j:ℕ):ℝ) ≤ x*r) :
    exp (topFactorialCorrection x k b j) ≤ exp (((b*j:ℕ):ℝ)*r) := by
  rw [topFactorialCorrection_exact hx hk (by omega) hxb hkj]
  have kpos : 0 < (k:ℝ) := by exact_mod_cast hk
  have xpos : 0 < (x:ℝ) := by exact_mod_cast hx
  have den : 0 < (x.descFactorial (b*j):ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr (by omega : b*j ≤ x)
  have small := Slots.small_factor hx hxj h
  have top : (x.descFactorial b:ℝ)^j ≤ (x:ℝ)^(b*j) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast x.descFactorial_le_pow b) j
  have coeff : ((k.descFactorial j:ℝ)/(k:ℝ)^j)^2 ≤ 1 := by
    refine le_trans (pow_le_pow_left₀ (by positivity) ((div_le_one (by positivity)).mpr ?_) 2) (by norm_num)
    exact_mod_cast k.descFactorial_le_pow j
  refine (div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) coeff) den.le).trans ?_
  apply (div_le_iff₀ den).mpr
  refine top.trans ?_
  have eq : (x:ℝ)^(b*j) = exp (((b*j:ℕ):ℝ)*r)*((x:ℝ)*exp (-r))^(b*j) := by
    rw [mul_pow,←exp_natCast_mul, mul_left_comm, ←exp_add]
    simp
  rw [eq]
  exact mul_le_mul_of_nonneg_left small (exp_pos _).le

theorem poisson_tail_tilt (A : Finset ℕ) {S R t : ℝ} (hS : 0 ≤ S)
    (support : ∀ j ∈ A, R ≤ (j:ℝ)) :
    ∑ j ∈ A, poissonMass S j * exp (t*j) ≤ exp (S*(exp (1+t)-1)-R) := by
  have sum := poissonMGF_hasSum S (1+t)
  have nonneg (j : ℕ) : 0 ≤ poissonMass S j * exp ((1+t)*((j:ℝ)-S)) := by unfold poissonMass; positivity
  have bound := sum.summable.sum_le_tsum A (fun j _ => nonneg j)
  rw [sum.tsum_eq] at bound
  calc
    _ ≤ exp ((1+t)*S-R) * ∑ j ∈ A, poissonMass S j * exp ((1+t)*((j:ℝ)-S)) := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [mul_left_comm, ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [support j hj])) (by unfold poissonMass; positivity)
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left bound (exp_pos _).le).trans_eq ?_
      rw [poissonMGF,← exp_add]
      congr 1
      ring

theorem topCoincidence_tail (A : Finset ℕ) {x k b : ℕ} (hx : 0 < x) (hk : 0 < k) (hb : b ≤ x)
    {r : ℝ} (small : exp (1+b*r) ≤ 4)
    (support : ∀ j ∈ A, 2*(b*j) ≤ x ∧ j ≤ k ∧ ((b*j:ℕ):ℝ) ≤ x*r ∧ 10*topPoissonMean x k b ≤ j) :
    ∑ j ∈ A, topCoincidenceFactor x k b j ≤ exp (-6*topPoissonMean x k b) := by
  let S := topPoissonMean x k b
  have hS : 0 ≤ S := by unfold S topPoissonMean; positivity
  have tilt := poisson_tail_tilt A hS (R:=10*S) (t:=(b:ℝ)*r) (fun j hj => (support j hj).2.2.2)
  have before : ∑ j ∈ A, exp (-S)*topCoincidenceFactor x k b j ≤ exp (S*(exp (1+b*r)-1)-10*S) := by
    refine (sum_le_sum (g:=fun j => poissonMass S j * exp ((b:ℝ)*r*j)) fun j hj => ?_).trans tilt
    obtain ⟨hl,hr,room,_⟩ := support j hj
    have h := topFactorialCorrection_coarse hx hk hl hb hr room
    rw [topCoincidenceFactor_poisson hx hk (by omega : b*j ≤ x) hb hr]
    refine mul_le_mul_of_nonneg_left ?_ (by change 0 ≤ poissonMass S j; unfold poissonMass; positivity)
    simpa only [Nat.cast_mul, mul_right_comm (b:ℝ)] using h
  rw [← mul_sum, ← le_div_iff₀' (exp_pos (-S)), ← exp_sub] at before
  refine before.trans (exp_le_exp.mpr ?_)
  nlinarith only [mul_le_mul_of_nonneg_left small hS]

end Response.Zigzag.Replica.FibreRepair

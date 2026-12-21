module

public import Response.Regular.RegularDecay
public import Response.Regular.ProfileMoments
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {k d t : ℝ}

def momentConstant := 256 * exp 2 * (10000*(1+127)) * 127 * exp 2 * 150000

theorem subMass_unit (hk : 0 < k) (card : (Fintype.card C:ℝ) = k) :
    subMass (hardSet C) (hardSet C) (1/k) ≤ exp 2 := by
  have m : (1+1/k)^(Fintype.card C) ≤ exp 1 := by
    refine (pow_le_pow_left₀ (by positivity : 0 ≤ 1+1/k)
      (show 1+1/k ≤ exp (1/k) by linarith only [add_one_le_exp (1/k)]) _).trans_eq ?_
    rw [← exp_natCast_mul,card,mul_one_div,div_self hk.ne']
  rw [subMass,hard_card]
  refine (mul_le_mul m m (by positivity) (exp_pos _).le).trans_eq ?_
  rw [← exp_add,one_add_one_eq_two]

theorem moment_coefficient (hk : 0 < k) (card : (Fintype.card C:ℝ) = k)
    (hd : 0 ≤ d) (size : d ≤ k*root100 k) (large : momentConstant ≤ root100 k)
    {U : ℝ} (un : 0 ≤ U) (hu : U ≤ root100 k/k) :
    256 * exp 2 * d^2 * (10000*(1+((127:ℕ):ℝ))*normFactor C 127 k U) ≤ root100 k^4 := by
  have m := subMass_unit hk card
  have p : 0 ≤ subMass (hardSet C) (hardSet C) (1/k) := by unfold subMass; positivity
  have w : 0 < root100 k := exp_pos _
  have r := mul_le_mul m (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 150000))
    (by positivity : 0 ≤ 1/k)) (by positivity) (exp_pos _).le
  unfold normFactor
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd size 2)
    (by positivity)) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r
    (Nat.cast_nonneg (α:=ℝ) 127)) (by positivity)) (by positivity) (by positivity)).trans ?_
  refine le_trans (b := momentConstant*root100 k^3) (le_of_eq ?_) ?_
  · unfold momentConstant
    push_cast
    field_simp
  exact (mul_le_mul_of_nonneg_right large (by positivity : 0 ≤ root100 k^3)).trans_eq (by ring)

end Response.Regular

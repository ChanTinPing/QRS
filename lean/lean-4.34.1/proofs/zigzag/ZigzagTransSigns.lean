module

public import ZigzagTransRepeat
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition

variable {I J : Type} [Fintype J] [DecidableEq J]


def byColumn (key : I → J) (C : Finset I) (a : I → ℝ) (j : J) :=
  ∑ i ∈ C, if key i = j then a i else 0

theorem byColumn_total (key : I → J) (C : Finset I) (a : I → ℝ) :
    ∑ j, byColumn key C a j = ∑ i ∈ C, a i := by
  unfold byColumn
  rw [sum_comm]
  simp

omit [Fintype J] in
theorem column_tilt (key : I → J) (C : Finset I) (a : I → ℝ)
    (hn : ∀ i, 0 ≤ a i) (B : Finset J) :
    (∑ A ∈ C.powerset, ∏ i ∈ A, (if key i ∈ B then 2*a i else 0)) ≤
      ∏ j ∈ B, exp (2*byColumn key C a j) := by
  let f (i : I) : ℝ := if key i ∈ B then 2*a i else 0
  have h : (∏ i ∈ C, (f i+1)) = ∑ A ∈ C.powerset, ∏ i ∈ A, f i := by
    rw [prod_add]
    simp only [prod_const_one,mul_one]
  rw [← h]
  have e : (∑ j ∈ B, 2*byColumn key C a j) = ∑ i ∈ C, f i := by
    unfold byColumn
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp [f,mul_ite]
  rw [← exp_sum,e,exp_sum]
  exact prod_le_prod₀ (fun i _ => by unfold f; split <;> positivity [hn i])
    (fun _ _ => add_one_le_exp _)

theorem sign_cost (x : ℝ) : exp (2*x) + 1 ≤ 2*exp (x+x^2/2) := by
  rw [exp_add,show 2*x = x+x by ring,exp_add]
  have e := mul_le_mul_of_nonneg_left (cosh_le_exp_half_sq x) (exp_pos x).le
  rw [cosh_eq,← mul_div_assoc,mul_add,← exp_add x (-x),add_neg_cancel,exp_zero] at e
  linarith

theorem signed_expansion (key : I → J) (C : Finset I) (a : I → ℝ) (hn : ∀ i, 0 ≤ a i) :
    (∑ A ∈ C.powerset, (2:ℝ)^repetitions key A * ∏ i ∈ A, a i) ≤
      exp ((∑ i ∈ C, a i) + ∑ j, (byColumn key C a j)^2/2) := by
  let x := byColumn key C a
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^Fintype.card J by positivity)
  rw [mul_sum]
  refine (sum_le_sum fun A _ => fibre_expansion key a hn A).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun B _ => column_tilt key C a hn B).trans ?_
  have e : (∏ j, (exp (2*x j)+1)) =
      ∑ B ∈ (univ : Finset J).powerset, ∏ j ∈ B, exp (2*x j) := by
    rw [prod_add]
    simp only [prod_const_one,mul_one]
  rw [← e,← byColumn_total key C a,← sum_add_distrib,exp_sum,← card_univ,
    ← prod_const,← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => by positivity) (fun _ _ => sign_cost _)
#print axioms signed_expansion

end Response.Zigzag.Replica.FibreRepair.Transition
end

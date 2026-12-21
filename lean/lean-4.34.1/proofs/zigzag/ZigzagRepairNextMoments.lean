module

public import ZigzagRepairNextBudget
public import ZigzagRepairNextConditional
@[expose] public section

/-! First and second moments can be supplied separately, on each
residue for the first and jointly on ordered pairs for the second. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

variable {I : Type} [Fintype I] {G : Graph n} {K : ℕ} {room : Block n → Prop} {ε η : ℝ}

theorem square_error_bound {J : Type} [Fintype J] [Nonempty J] (z : J → ℝ)
    (first : 1-ε ≤ finiteMean z)
    (second : finiteMean (fun X => (z X)^2) ≤ 1+η) :
    finiteMean (fun X => (1-z X)^2) ≤ 2*ε+η := by
  have one : finiteMean (fun _ : J => 1) = 1 := by
    rw [finiteMean,sum_const,card_univ,nsmul_eq_mul,mul_one,div_self (by positivity)]
  have h : finiteMean (fun X => (1-z X)^2) =
      finiteMean (fun _ : J => 1)-2*finiteMean z+finiteMean (fun X => (z X)^2) := by
    simp only [show ∀ x : ℝ, (1-x)^2 = 1-2*x+x^2 by intro; ring, finiteMean,
      sum_add_distrib,sum_sub_distrib,← mul_sum,add_div,sub_div,mul_div_assoc]
  linarith only [h,one,first,second]

theorem Budget.of_moments (a : I → Trial G b K room) (c : I → ℝ) (z : I → Graph n → ℝ)
    (nn : ∀ i, 0 ≤ c i) (mass : ∑ i, c i = 1)
    (dom : ∀ i X, z i X ≤ (a i).density X)
    (positive : ∀ i X, 0 ≤ z i X)
    (first : ∀ i, 1-ε ≤ finiteMean (z i))
    (second : (∑ i, ∑ j, c i * c j * finiteMean (fun X => z i X * z j X)) ≤ 1+η) :
    Budget G b K room (2*ε+η) := by
  let Z X := ∑ i, c i * z i X
  refine ⟨I, inferInstance, a,c,Z,nn,mass,?_,square_error_bound Z ?_ ?_⟩
  · intro X
    apply le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (dom i X) (nn i))
    apply le_mul_of_one_le_left _ (by norm_num)
    exact sum_nonneg fun i _ => mul_nonneg (nn i) ((positive i X).trans (dom i X))
  · calc
      _ = ∑ i, c i * (1-ε) := by rw [← sum_mul,mass,one_mul]
      _ ≤ ∑ i, c i * finiteMean (z i) := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (first i) (nn i)
      _ = _ := by
        simp only [finiteMean,Z,← mul_div_assoc,mul_sum,sum_div]
        rw [sum_comm]
  · refine le_trans (le_of_eq ?_) second
    have h (X : Graph n) : (Z X)^2 = ∑ i, ∑ j, (c i * c j) * (z i X * z j X) := by
      unfold Z
      rw [sq,sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
    simp only [finiteMean,h,← mul_div_assoc,mul_sum,sum_div]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm

theorem ConditionalBudget.of_moments (z : Graph n → ℝ)
    (support : ∀ H ∈ fibre (seen G b), z H ≠ 0 → OnFibre G H b K)
    (first : (fibre (seen G b)).card * (1-ε) ≤ ∑ H ∈ fibre (seen G b), z H)
    (second : (∑ H ∈ fibre (seen G b), (z H)^2) ≤ (fibre (seen G b)).card * (1+η)) :
    ConditionalBudget G b K (2*ε+η) := by
  refine ⟨z,support,?_⟩
  simp only [show ∀ x : ℝ, (1-x)^2 = 1-2*x+x^2 by intro; ring, sum_add_distrib,
    sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
  linarith only [first,second]

#print axioms Budget.of_moments
#print axioms ConditionalBudget.of_moments

end Response.Zigzag.Replica.FibreRepair

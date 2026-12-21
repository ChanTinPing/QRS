module

public import ZigzagRepairNextBoost
@[expose] public section

/-! Elementary-symmetric bounds in exponential form, with a marked
set of vertices. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Distance

variable {j : ℕ} {S : Block n} {q : ℝ}

theorem elem_exp {α : Type} [DecidableEq α] (Y : Finset α) (w : α → ℝ)
    (hw : ∀ A, 0 ≤ w A) (hj : 0 < j) {M : ℝ} (cost : ∑ A ∈ Y, w A ≤ M) :
    elem Y w j ≤ (exp 1 * M / j)^j := by
  have jp : 0 < (j:ℝ) := by positivity
  have mn : 0 ≤ M := (sum_nonneg fun _ _ => hw _).trans cost
  have p : ((j:ℝ)/exp 1)^j ≤ j.factorial := by
    rw [←log_le_log_iff (by positivity) (Nat.cast_pos.mpr j.factorial_pos),log_pow,
      log_div jp.ne' (exp_pos _).ne',log_exp]
    exact Witness.Lfac_lower j
  have z : 0 ≤ elem Y w j := sum_nonneg (fun _ _ => prod_nonneg fun A _ => hw A)
  apply (mul_le_mul_iff_right₀ (pow_pos (div_pos jp (exp_pos 1)) j)).mp
  refine (mul_le_mul_of_nonneg_right p z).trans ((elem_bound Y w j hw).trans ?_)
  rw [←mul_pow,show (j:ℝ)/exp 1*(exp 1*M/j) = M by field_simp]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => hw _) cost _

theorem intersection_le (S : Block n) (P : Menu n) :
    (S ∩ cover P).card ≤ ∑ A ∈ P, (S ∩ A).card := by
  have sub : S ∩ cover P ⊆ P.biUnion (fun A => S ∩ A) := by
    intro x hx
    obtain ⟨e,m⟩ := mem_inter.mp hx
    obtain ⟨A,ha,u⟩ := mem_biUnion.mp m
    exact mem_biUnion.mpr ⟨A,ha,mem_inter.mpr ⟨e,u⟩⟩
  exact (card_le_card sub).trans card_biUnion_le

def dense (S : Block n) (P : Menu n) (b : ℕ) :=
  b*P.card < 2*(S ∩ cover P).card

theorem weighted_second (hj : 0 < j) (hq : 1 ≤ q) (small : q^2 * S.card ≤ n)
    (room : 2*q^2*(↑(b+1):ℝ) ≤ n) :
    (∑ P ∈ ((catalogue n b).powersetCard j).filter (fun P => dense S P b),
      ∏ A ∈ P, price A) ≤
      (exp 1 * ((2:ℝ)^(b+1)*weight n b) / j / q^b)^j := by
  have qp := zero_lt_one.trans_le hq
  let w (A : Block n) := price A * (q^2)^(S ∩ A).card
  have nn (A : Block n) : 0 ≤ w A := mul_nonneg (price_pos _).le (by positivity)
  rw [div_pow,le_div_iff₀ (by positivity),sum_mul]
  refine le_trans ?_ (elem_exp _ w nn hj (boost_catalogue (one_le_pow₀ hq) small room))
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => prod_nonneg (fun A _ => nn A)))
  intro P hP
  obtain ⟨h,a⟩ := mem_filter.mp hP
  have e := (mem_powersetCard.mp h).2
  unfold w
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,←pow_mul,←pow_mul]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq ?_)
    (prod_nonneg fun _ _ => (price_pos _).le)
  rw [←e]
  exact (le_of_lt a).trans (Nat.mul_le_mul_left _ (intersection_le _ _))

#print axioms weighted_second
end Distance

end Response.Zigzag.Replica.FibreRepair

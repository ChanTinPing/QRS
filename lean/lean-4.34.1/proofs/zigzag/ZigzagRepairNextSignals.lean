module

public import ZigzagRepairNextMarked
public import ZigzagRepairNextRent
@[expose] public section

/-! Two ordered lists of disjoint large classes, with the second
list required to cover more than half the vertices of the first. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Distance

variable {P Q : Menu n} {j : ℕ} {q : ℝ}

def lists (n b j : ℕ) :=
  ((catalogue n b).powersetCard j).filter (Match (catalogue n b) b)

def rivals (P : Menu n) (b j : ℕ) :=
  (lists n b j).filter (fun Q => dense (cover P) Q b ∧ crosses P Q)

def signals (G : Graph n) (b j : ℕ) :=
  ∑ P ∈ lists n b j, ∑ Q ∈ rivals P b j, Zigzag.miss (internal P ∪ internal Q) G

def scale (n b : ℕ) (q : ℝ) :=
  exp 1 * weight n b * (exp 1 * ((2:ℝ)^(b+1)*weight n b) / q^b) * rent b

theorem weight_nn (n b : ℕ) : 0 ≤ weight n b := by unfold weight expected; positivity

theorem charge_row (p : P ∈ lists n b j) (hj : 0 < j) (hq : 1 ≤ q)
    (small : q^2 * (cover P).card ≤ n) (room : 2*q^2*(↑(b+1):ℝ) ≤ n) :
    (∑ Q ∈ rivals P b j, ∑ G : Graph n, Zigzag.miss (internal P ∪ internal Q) G) ≤
      Fintype.card (Graph n) * (∏ A ∈ P, price A) * rent b ^ j *
        (exp 1 * ((2:ℝ)^(b+1)*weight n b) / j / q^b)^j := by
  obtain ⟨hp,m⟩ := mem_filter.mp p
  let Z : ℝ := Fintype.card (Graph n) * (∏ A ∈ P, price A) * rent b ^ j
  have zn : 0 ≤ Z := mul_nonneg (mul_nonneg (by positivity)
    (prod_nonneg fun A _ => (price_pos A).le)) (by unfold rent; positivity)
  have u (Q : Menu n) (h : Q ∈ rivals P b j) :
      (∑ G : Graph n, Zigzag.miss (internal P ∪ internal Q) G) ≤ Z * ∏ A ∈ Q, price A := by
    obtain ⟨e,_,c⟩ := mem_filter.mp h
    have a := pair_cost m (mem_filter.mp e).2 c
    rw [(mem_powersetCard.mp hp).2] at a
    rw [mass_miss (union_subset (internal_legal P) (internal_legal Q)),←mul_one_div]
    refine (mul_le_mul_of_nonneg_left a (by positivity)).trans_eq ?_
    unfold Z
    ring
  have sub : rivals P b j ⊆ ((catalogue n b).powersetCard j).filter (fun Q => dense (cover P) Q b) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2.1⟩
  refine (sum_le_sum u).trans ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => prod_nonneg fun A _ => (price_pos A).le)).trans
    (weighted_second hj hq small room)) zn

theorem signals_bound (hj : 0 < j) (hq : 1 ≤ q)
    (small : ∀ P ∈ lists n b j, q^2 * (cover P).card ≤ n)
    (room : 2*q^2*(↑(b+1):ℝ) ≤ n) :
    (∑ G : Graph n, signals G b j) ≤ Fintype.card (Graph n) * (scale n b q / j^2)^j := by
  have h (P : Menu n) (p : P ∈ lists n b j) := charge_row p hj hq (small P p) room
  unfold signals
  rw [sum_comm]
  simp_rw [sum_comm (s:=univ) (t:=rivals _ b j)]
  refine (sum_le_sum h).trans ?_
  rw [←sum_mul,←sum_mul,←mul_sum]
  have u : (∑ P ∈ lists n b j, ∏ A ∈ P, price A) ≤ (exp 1 * weight n b / j)^j :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
      prod_nonneg (fun A _ => (price_pos A).le))).trans
        (elem_exp _ price (fun A => (price_pos A).le) hj (price_sum n b))
  have wn := weight_nn n b
  have rn : 0 ≤ rent b := by unfold rent; positivity
  have qp := zero_lt_one.trans_le hq
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (Fintype.card (Graph n):ℝ)))
    (by positivity)) (by positivity)).trans_eq ?_
  rw [mul_assoc,mul_assoc,←mul_pow,←mul_pow]
  unfold scale
  congr 2
  ring

#print axioms signals_bound
end Distance

end Response.Zigzag.Replica.FibreRepair

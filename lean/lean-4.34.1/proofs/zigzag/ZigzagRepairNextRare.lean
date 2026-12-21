module

public import ZigzagRepairNextBatch
public import ZigzagRepairNextCollisions
@[expose] public section

/-! The matching-distance estimate holds simultaneously over all
same-size batches, outside a rare event on the original graph. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Distance
open Filter
open scoped Topology

variable {u r : ℕ → ℕ} {a : ℝ}

theorem rim_rate (h : Peak u r a) : OrderAt u (fun i => rim (u i) (r i)) (-1) := by
  have he := h.dyadic.div (OrderAt.fixed h.large
    (show 0 < (2:ℝ)^(4:ℝ) by positivity))
  have ht := (h.small.mul (OrderAt.base h.large)).div he
  norm_num at ht
  apply ht.cong
  filter_upwards with i
  rw [rim,Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_natCast]
  norm_num

theorem collisions_rare (h : Peak u r a) (ha : a ≤ 4/3) :
    rare (fun i => collisions (u i) (r i)) := by
  have near := ((rim_rate h).nat 2).add (h.sharp_tail.nat 7) h.large
  have far := ((base_rate h).nat 3).add (h.sharp_ratio.nat 4) h.large
  have both := near.add (h.amount.mul far) h.large
  have limit := (h.small.mul (h.amount.mul both)).zero h.large (by
    push_cast
    rw [max_eq_right (by norm_num : (2:ℝ)* -1 ≤ 7 * -(1/5)),
      max_eq_left (by norm_num : (4:ℝ)* -(4/5) ≤ 3 * -1)]
    rcases le_total (7 * -(1/5:ℝ)) (a + 3 * -1) with e|e
    · rw [max_eq_right e]; linarith
    rw [max_eq_left e]; linarith)
  have one := OrderAt.fixed h.large zero_lt_one
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds limit
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  filter_upwards [h.lt,h.sharp_ratio.smaller one h.large (by norm_num),
    h.sharp_tail.smaller one h.large (by norm_num),(rim_rate h).smaller one h.large (by norm_num)]
    with i e f g l
  exact collisions_bound e.le f.le g.le l.le

theorem alarm_rare (h : Peak u r a) (ha : a ≤ 4/3) :
    rare (fun i => alarm (u i) (r i)) := by
  have limit := ((OrderAt.fixed h.large (by norm_num : (0:ℝ) < 2)).mul
    ((OrderAt.base h.large).power (-0.1))).zero h.large (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds limit
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  filter_upwards [scale_window h ha] with i hi
  exact hi.alarm_le

theorem size_cost (b : ℕ) : exp (-1.05*b) ≤ 1 / ((2:ℝ)^b)^(1.5:ℝ) := by
  rw [←log_le_log_iff (exp_pos _) (by positivity),log_exp,log_div (by norm_num)
    (by positivity),log_one,log_rpow (by positivity),log_pow]
  linarith only [mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) b),
    Nat.cast_nonneg (α:=ℝ) b]

def excessive (n b : ℕ) := (univ : Finset (Graph n)).filter fun G =>
  1/2 < ((listed G b).card:ℝ)^2 * exp (-1.05*b)

theorem excessive_rare (h : Peak u r a) (ha : a ≤ 4/3) :
    rare (fun i => excessive (u i) (r i)) := by
  have limit := (OrderAt.base h.large).power 1.4
  have both := (count_tail h limit (by linarith)).add (count_tail (Residue.shift h) limit (by linarith))
  have cost := (((limit.add limit h.large).nat 2).div (h.dyadic.power 1.5)).smaller
    (OrderAt.fixed h.large (by norm_num : (0:ℝ) < 1/2)) h.large (by norm_num)
  apply both.sub
  filter_upwards [cost] with i hi
  intro G hG
  by_contra bad
  have e := (mem_filter.mp hG).2
  simp only [mem_union,mem_filter,mem_univ,true_and,not_or,not_lt] at bad
  have le : ((Large.robust G (r i)).card:ℝ) ≤ count (r i) G := Nat.cast_le.mpr (card_filter_le _ _)
  have bound := add_le_add (le.trans bad.1) bad.2
  apply e.not_ge
  rw [listed,deck_count,Nat.cast_add]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) bound 2) (size_cost _)
    (exp_pos _).le (by positivity)).trans ?_
  rw [mul_one_div]
  exact hi.le

def exceptional (n b : ℕ) := collisions n b ∪ alarm n b ∪ excessive n b

theorem exceptional_rare (h : Peak u r a) (ha : a ≤ 4/3) :
    rare (fun i => exceptional (u i) (r i)) :=
  ((collisions_rare h ha).add (alarm_rare h ha)).add (excessive_rare h ha)

theorem all_batches {G : Graph n} {m : ℕ} (hb : 50 ≤ b) (hm : 100*m*(b+1) ≤ n)
    (g : G ∉ exceptional n b) (q : ℕ × ℕ) (i : batch G b m q) :
    nearby (left i.val.1 i.val.2) (fun j : batch G b m q => left j.val.1 j.val.2)
      (fun _ => ((batch G b m q).card:ℝ)⁻¹) ≤ 2 / (batch G b m q).card := by
  simp only [exceptional,mem_union,not_or] at g
  have s : Isolated G b := by
    by_contra h
    exact g.1.1 (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact batch_row hb hm (packing (by omega) s g.1.2)
    (not_lt.mp (fun h => g.2 (mem_filter.mpr ⟨mem_univ _,h⟩))) i

#print axioms exceptional_rare
#print axioms all_batches
end Distance

end Response.Zigzag.Replica.FibreRepair

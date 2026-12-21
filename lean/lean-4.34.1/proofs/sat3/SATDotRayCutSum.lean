module

public import SATDotRayHigh
@[expose] public section

namespace Response.SATSign.Middle.NorthFinite.Atom.Markov
open Finset
noncomputable section
set_option maxHeartbeats 800000

def bill (r l : ℕ) := cost (costAt (group r) (min l 26))
def omitted (r l : ℕ) :=
  if r < 98 then if l < 26 then 0 else cost (full r) else bill r l

theorem sum_bill (i : Arms.Idx) (t g : ℕ) (hg : g ≤ 7) :
    HasSum (fun l => cost (costAt g (min l 26)) * actB i t l) (incl (costAt g) (actB i t)) := by
  have hp := (bucket_bounds g hg).2
  have he : charge (fun j => costAt g j-costAt g 26) (actB i t) 26 =
      (∑ j ∈ range 26, cost (costAt g (min j 26)) * actB i t j) -
        cost (costAt g 26)*mass (actB i t) 26 := by
    rw [charge,weighted,mass,mul_sum,←sum_sub_distrib]
    refine sum_congr rfl ?_
    intro j hj
    rw [min_eq_left (mem_range.mp hj).le,←sub_mul]
    rw [cost,Nat.cast_sub (hp j (mem_range.mp hj)),sub_div]
    rfl
  rw [←hasSum_nat_add_iff' 26,incl,he]
  convert! (right_tail i t).mul_left (cost (costAt g 26)) using 1
  · funext n
    rw [min_eq_right (by omega)]
  · ring

theorem sum_high (i : Arms.Idx) (s t : ℕ) :
    HasSum (fun r => actA i (s+1) r * incl (costAt (group r)) (actB i t))
      (highFee (actA i (s+1)) (actB i t)) := by
  rw [←hasSum_nat_add_iff' 98,highFee,add_sub_cancel_left]
  convert! (left_tail i s).mul_right (incl last (actB i t)) using 1

def omitCost (y : ℕ → ℝ) (r : ℕ) :=
  if r < 98 then cost (full r)*(1-mass y 26) else incl last y

theorem sum_omitted (i : Arms.Idx) (t r : ℕ) :
    HasSum (fun l => omitted r l * actB i t l) (omitCost (actB i t) r) := by
  by_cases h : r < 98
  · rw [← hasSum_nat_add_iff' 26,omitCost,ite_eq_left h]
    have he : (∑ l ∈ range 26, omitted r l * actB i t l) = 0 :=
      sum_eq_zero (fun l hl => by rw [omitted,ite_eq_left h,ite_eq_left (mem_range.mp hl),zero_mul])
    rw [he,sub_zero]
    convert! (right_tail i t).mul_left (cost (full r)) using 1
    funext l
    rw [omitted,ite_eq_left h,ite_eq_right (by omega)]
  · have hg : group r = 7 := by unfold group;split_ifs <;> omega
    simpa only [omitCost,omitted,ite_eq_right h,bill,hg,last] using sum_bill i t 7 (by decide)

theorem sum_low (i : Arms.Idx) (s t : ℕ) :
    HasSum (fun r => actA i (s+1) r * omitCost (actB i t) r)
      (ExactFee full last (actA i (s+1)) (actB i t)) := by
  have he : (∑ r ∈ range 98, actA i (s+1) r * omitCost (actB i t) r) =
      charge full (actA i (s+1)) 98 * (1-mass (actB i t) 26) := by
    rw [charge,weighted,sum_mul]
    refine sum_congr rfl ?_
    intro r hr
    rw [omitCost,ite_eq_left (mem_range.mp hr),←mul_assoc,mul_comm (actA i (s+1) r)]
  rw [←hasSum_nat_add_iff' 98,ExactFee,he,add_sub_cancel_right]
  have hf : (fun r : ℕ => actA i (s+1) (r+98) * omitCost (actB i t) (r+98)) =
      (fun r : ℕ => actA i (s+1) (r+98) * incl last (actB i t)) := by
    funext r
    rw [omitCost, ite_eq_right (by omega)]
  change HasSum (fun r : ℕ => actA i (s+1) (r+98) * omitCost (actB i t) (r+98)) _
  rw [hf]
  exact (left_tail i s).mul_right (incl last (actB i t))

#print axioms sum_bill
#print axioms sum_high
#print axioms sum_omitted
#print axioms sum_low
end
end Response.SATSign.Middle.NorthFinite.Atom.Markov


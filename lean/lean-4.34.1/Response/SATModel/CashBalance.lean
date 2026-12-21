module

public import Response.SATModel.Disburse
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

def running (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => running f n + f n

theorem running_eq (f : ℕ → ℕ) (n : ℕ) : running f n = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [running]
  | succ n ih => rw [running,ih,sum_range_succ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem paid_price : running inside 861 = 999999999999999999993236078766235419348997606052440435 := by decide +kernel

theorem counted (n : ℕ) :
    ∑ i ∈ range n,pay i = (running inside n:ℝ)/(cash:ℝ) := by
  simp only [pay,←sum_div,running_eq,Nat.cast_sum]

theorem paid_balance :
    (0.99999999999999999999:ℝ) ≤ ∑ i ∈ range 861,pay i ∧
      ∑ i ∈ range 861,pay i ≤ 1 := by
  rw [counted,paid_price]
  norm_num [cash]

def lowerArm : Space := ∑ i ∈ range 861, pay i • letter (position i)

#print axioms paid_balance
end Response.SATModel.Field.Mesh

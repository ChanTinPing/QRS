module

public import Response.SATModel.Ticks
public import Mathlib.Data.Nat.Sqrt
@[expose] public section

namespace Response.SATModel.Field.Mesh

def firstRoot (n : ℕ) :=
  if n < 10^30 then 10^15 else if n < 10^32 then 10^16 else
  if n < 10^34 then 10^17 else if n < 10^36 then 10^18 else
  if n < 10^38 then 10^19 else 10^20

def fastRoot (n : ℕ) : ℕ → ℕ
  | 0 => firstRoot n
  | k+1 => let a := fastRoot n k; min a ((a+n/a)/2)

def exactRoot (n : ℕ) :=
  let a := fastRoot n 12
  if a^2 ≤ n ∧ n < (a+1)^2 then a else n.sqrt

theorem root_eq (n : ℕ) : exactRoot n = n.sqrt := by
  unfold exactRoot; dsimp only
  split
  · exact Nat.eq_sqrt'.mpr (by assumption)
  · rfl

def enter (j : ℕ) :=
  let t := ticks j
  t * exactRoot (t*10^20) / j

def interval (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => interval a k + enter (a+k+1)

set_option maxRecDepth 14000
set_option maxHeartbeats 10000000
theorem first_interval : interval 0 500 = 925404193373826548815430551930204858215 :=
  by decide +kernel

#print axioms root_eq
#print axioms first_interval
end Response.SATModel.Field.Mesh

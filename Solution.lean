module
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic.NormNum
@[expose] public section
open NNReal Finset
noncomputable section
namespace Response.QRS.Examples
def shared (a b : Bool) : ℝ≥0 := if a = b then 1/2 else 0
def independent (_ _ : Bool) : ℝ≥0 := 1/4
def agree (p : Bool → Bool → ℝ≥0) := ∑ a, p a a
theorem diagonal :
    agree shared = 1 ∧ agree independent = 1/2 := by
  norm_num [agree,Fintype.sum_bool,shared,independent]
end Response.QRS.Examples

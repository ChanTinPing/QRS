module

public import Response.QRS.Coarse
public import Mathlib.Tactic.NormNum
@[expose] public section
open NNReal Finset
noncomputable section
namespace Response.QRS.Examples

def shared (a b : Bool) : ℝ≥0 := if a = b then 1/2 else 0
def independent (_ _ : Bool) : ℝ≥0 := 1/4

theorem marginals (a : Bool) :
    (∑ b, shared a b) = 1/2 ∧ (∑ b, shared b a) = 1/2 ∧
    (∑ b, independent a b) = 1/2 ∧ (∑ b, independent b a) = 1/2 := by
  cases a <;> norm_num [Fintype.sum_bool,shared,independent]

def agree (p : Bool → Bool → ℝ≥0) := ∑ a, p a a

theorem diagonal :
    agree shared = 1 ∧ agree independent = 1/2 := by
  norm_num [agree,Fintype.sum_bool,shared,independent]

def unequal (a b : Bool) : ℝ≥0 :=
  if a = b then 0 else (1/2) * (if b then 1/4 else 3/4)

def retained (a : Bool) := ∑ b, unequal a b

theorem selection :
    retained false = 1/8 ∧ retained true = 3/8 ∧
    massTotal retained = 1/2 ∧ normalizeMass retained true = 3/4 := by
  norm_num [retained,unequal,normalizeMass,massTotal,Fintype.sum_bool]
end Response.QRS.Examples
#print axioms Response.QRS.Examples.selection

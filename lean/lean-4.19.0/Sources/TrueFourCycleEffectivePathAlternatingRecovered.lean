module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

def effectivePathFlagReal (b : Bool) : ℝ := if b then 1 else 0

def effectiveFailChain : List Bool→Bool
  | [] => true
  | b::bs => !(b && effectiveFailChain bs)

def effectiveFlagPrefix (b : List Bool) (k : ℕ) : ℝ :=
  ((b.take k).map effectivePathFlagReal).prod

theorem effective_fail_chain_expansion (b : List Bool) :
    effectivePathFlagReal (effectiveFailChain b) =
      ∑ k ∈ range (b.length+1),(-1:ℝ)^k*effectiveFlagPrefix b k := by
  induction b with
  | nil => simp [effectiveFlagPrefix,effectivePathFlagReal,effectiveFailChain]
  | cons x xs ih =>
    have hFlag : effectivePathFlagReal ((! (x && effectiveFailChain xs))) =
        1-effectivePathFlagReal x*effectivePathFlagReal (effectiveFailChain xs) := by
      cases x <;> cases effectiveFailChain xs <;> norm_num [effectivePathFlagReal]
    change effectivePathFlagReal (!(x && effectiveFailChain xs)) = _
    rw [List.length_cons, sum_range_succ',hFlag,ih]
    have hp (k : ℕ) : effectiveFlagPrefix (x::xs) (k+1) =
        effectivePathFlagReal x*effectiveFlagPrefix xs k := by
      simp [effectiveFlagPrefix]
    simp only [hp,pow_succ,pow_zero,one_mul]
    rw [show effectiveFlagPrefix (x::xs) 0=1 from rfl]
    rw [show (∑ k ∈ range (xs.length + 1),
          (-1 : ℝ)^k * (-1) * (effectivePathFlagReal x * effectiveFlagPrefix xs k)) =
          -effectivePathFlagReal x*(∑ k ∈ range (xs.length + 1),
          (-1 : ℝ)^k * effectiveFlagPrefix xs k) by
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        ring]
    ring

#print axioms effective_fail_chain_expansion
end
end JSP960.TrueFourCycle

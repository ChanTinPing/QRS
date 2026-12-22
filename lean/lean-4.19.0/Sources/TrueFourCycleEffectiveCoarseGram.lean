module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

def effectivePathEndpointMass {P V : Type*} [Fintype P] [DecidableEq V]
    (ends : P→V×V) (w : P→ℝ) (uv : V×V) : ℝ :=
  ∑ p, if ends p=uv then w p else 0

/-- A path-dependent omitted set only meets positive absolute mass. The
full centered offdiagonal Gram meets the already signed endpoint kernel.
This is the deterministic distinction needed for the coarser actual BFL
row guard; it does not assume a sharper sqrt(h) codegree error. -/
theorem effective_adjacent_coarse_gram_budget {P V : Type*} [Fintype P] [Fintype V] [DecidableEq V]
    (ends : P→V×V) (w : P→ℝ) (B : V→V→ℝ) (bad : P→Finset V)
    {ρ q C : ℝ} (hρ : 0≤ρ) (hq : 0≤q)
    (hne : ∀ p,(ends p).1 ≠ (ends p).2)
    (hGram : ∀ u v,u≠v→|∑ z,B u z*B v z|≤ρ)
    (hEntry : ∀ u v,|B u v|≤q)
    (hBad : ∀ p,((bad p).card:ℝ)≤C) :
    |∑ p,w p*(∑ z∈univ \ bad p,B (ends p).1 z*B (ends p).2 z)| ≤
      ρ*(∑ uv : V×V,|effectivePathEndpointMass ends w uv|) +
        (C*q*q)*(∑ p,|w p|) := by
  classical
  let g (uv : V×V) := if uv.1=uv.2 then 0 else ∑ z,B uv.1 z*B uv.2 z
  let qbad (p : P) := ∑ z∈bad p,B (ends p).1 z*B (ends p).2 z
  have hTab : ∀ a,|g a|≤ρ := by
    intro a
    by_cases ha : a.1=a.2
    · simpa [g,ha] using hρ
    · simpa [g,ha] using hGram a.1 a.2 ha
  have hRem (p : P) : |qbad p|≤C*q*q := by
    calc
      _ ≤ ∑ z∈bad p, |B (ends p).1 z*B (ends p).2 z| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _z∈bad p, q*q := by
        apply sum_le_sum
        intro z _
        rw [abs_mul]
        exact mul_le_mul (hEntry _ _) (hEntry _ _) (abs_nonneg _) hq
      _ = ((bad p).card:ℝ)*(q*q) := by simp
      _ ≤ C*(q*q) := mul_le_mul_of_nonneg_right (hBad p) (mul_nonneg hq hq)
      _ = _ := by ring
  have hg (p : P) : (∑ z∈univ \ bad p,B (ends p).1 z*B (ends p).2 z)=g (ends p)-qbad p := by
    have H := sum_sdiff (show bad p ⊆ univ from subset_univ _)
      (f:=fun z=>B (ends p).1 z*B (ends p).2 z)
    dsimp [g,qbad]
    rw [ite_eq_right (hne p)]
    linarith
  have hGroup : (∑ p,w p*g (ends p)) =
      ∑ a : V×V,effectivePathEndpointMass ends w a*g a := by
    conv_lhs =>
      enter [2,p]
      rw [show g (ends p)=(∑ a : V×V, if ends p=a then g a else 0) by simp]
    simp only [effectivePathEndpointMass,mul_sum,sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]
    rw [sum_comm]
  simp_rw [hg,mul_sub]
  rw [sum_sub_distrib,hGroup]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · calc
      _ ≤ ∑ a : V×V, |effectivePathEndpointMass ends w a*g a| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : V×V, ρ*|effectivePathEndpointMass ends w a| := by
        apply sum_le_sum
        intro a _
        rw [abs_mul,mul_comm ρ]
        exact mul_le_mul_of_nonneg_left (hTab a) (abs_nonneg _)
      _ = _ := (mul_sum _ _ _).symm
  · calc
      _ ≤ ∑ p, |w p*qbad p| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ p, (C*q*q)*|w p| := by
        apply sum_le_sum
        intro p _
        rw [abs_mul,mul_comm (C*q*q)]
        exact mul_le_mul_of_nonneg_left (hRem p) (abs_nonneg _)
      _ = _ := (mul_sum _ _ _).symm

#print axioms effective_adjacent_coarse_gram_budget
end
end JSP960.TrueFourCycle

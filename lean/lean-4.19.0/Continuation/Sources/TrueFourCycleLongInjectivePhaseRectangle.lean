module

public import TrueFourCycleLongInjectivePhaseBeta
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

def longInjectiveAlternatingPhase (J : ℕ) (u : ℝ) : ℝ :=
  ∑ a∈range (J+1),longInjectivePhaseTerm a (-u)

/-- The actually removed part is the *square* L×L, not an
a+b≤L triangle. This signed identity is before absolute values. -/
theorem longInjective_phase_rectangle_exact (J L : ℕ) (hL : L≤J) (u : ℝ) :
    (∑ a∈range (J+1),∑ b∈range (J+1),
      (if L<a ∨ L<b then longInjectivePhaseTerm a (-u)*longInjectivePhaseTerm b (-u) else 0)) =
    longInjectiveAlternatingPhase J u^2-longInjectiveAlternatingPhase L u^2 := by
  let F (a : ℕ) := longInjectivePhaseTerm a (-u)
  have hf : (range (J+1)).filter (fun a=>a≤L)=range (L+1) := by
    ext a
    simp only [mem_filter,mem_range]
    omega
  have hh : ∀ a b,
      (if L<a ∨ L<b then F a*F b else 0) =
        F a*F b-(if a≤L then F a else 0)*(if b≤L then F b else 0) := by
    intro a b
    by_cases ha : a≤L <;> by_cases hb : b≤L <;>
      simp [ha,hb,show L<a ↔ ¬a≤L by omega,show L<b ↔ ¬b≤L by omega]
  change (∑ a∈range (J+1),∑ b∈range (J+1),
    (if L<a ∨ L<b then F a*F b else 0))=_
  simp only [hh,sum_sub_distrib]
  have small : (∑ a∈range (J+1),if a≤L then F a else 0)=∑ a∈range (L+1),F a := by
    rw [←sum_filter,hf]
  simp only [←mul_sum,←sum_mul,small]
  simp [longInjectiveAlternatingPhase,F,pow_two]

end
end JSP960.TrueFourCycle

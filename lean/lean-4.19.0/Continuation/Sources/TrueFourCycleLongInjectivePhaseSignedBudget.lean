module

public import TrueFourCycleLongInjectivePhaseRectangle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section

def longInjectivePhaseComplement (L : ℕ) (u : ℝ) :=
  Real.exp (-2*u)-(longInjectiveAlternatingPhase L u)^2

def longInjectivePhaseBudget (L : ℕ) (S : ℝ) :=
  1+((L+1:ℕ):ℝ)^2*(1+S)^(2*L)

theorem longInjective_phase_partial_sum_abs (L : ℕ) (S u : ℝ) (h : u∈Set.Icc 0 S) :
    |longInjectiveAlternatingPhase L u|≤((L+1:ℕ):ℝ)*(1+S)^L := by
  unfold longInjectiveAlternatingPhase
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hS : 0≤S := h.1.trans h.2
  have hBase : 1≤1+S := by linarith
  calc
    _ ≤ ∑ a∈range (L+1),(1+S)^L := by
      apply sum_le_sum
      intro a ha
      have ha' : a≤L := by have hh := mem_range.mp ha; omega
      have hF : (1:ℝ)≤(Nat.factorial a:ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos a)
      rw [longInjectivePhaseTerm,abs_div,abs_pow,abs_neg,abs_of_nonneg h.1,
        abs_of_nonneg (zero_le_one.trans hF)]
      refine ((div_le_self (pow_nonneg h.1 _) hF).trans ?_).trans
        (pow_le_pow_right₀ hBase ha')
      exact pow_le_pow_left₀ h.1 (by linarith only [h.2]) _
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]

theorem longInjective_phase_complement_bound (L : ℕ) (S u : ℝ) (h : u∈Set.Icc 0 S) :
    |longInjectivePhaseComplement L u|≤longInjectivePhaseBudget L S := by
  have hp := longInjective_phase_partial_sum_abs L S u h
  have he : Real.exp (-2*u)≤1 := Real.exp_le_one_iff.mpr (by linarith only [h.1])
  have hs := pow_le_pow_left₀ (abs_nonneg _) hp 2
  have hF : |(longInjectiveAlternatingPhase L u)^2|≤
      ((L+1:ℕ):ℝ)^2*(1+S)^(2*L) := by
    rw [abs_pow,mul_comm 2 L,pow_mul]
    simpa only [mul_pow] using hs
  unfold longInjectivePhaseComplement longInjectivePhaseBudget
  have ht := abs_add_le (Real.exp (-2*u)) (-(longInjectiveAlternatingPhase L u)^2)
  exact (by simpa only [sub_eq_add_neg,abs_of_pos (Real.exp_pos _),abs_neg] using ht :
    |Real.exp (-2*u)-(longInjectiveAlternatingPhase L u)^2|≤
      Real.exp (-2*u)+|(longInjectiveAlternatingPhase L u)^2|).trans (add_le_add he hF)

/-- Signed nonempty-common principal control and the separate empty
common control. No absolute value is taken inside either ordered
Taylor sum. Both become negligible against the physical Q prefactor. -/
theorem longInjective_phase_principal_budget (L : ℕ) (S : ℝ) (hS : 0≤S) :
    |∫ u in (0:ℝ)..S, Real.exp (-2*(S-u))*longInjectivePhaseComplement L u|
      ≤S*longInjectivePhaseBudget L S ∧
    |longInjectivePhaseComplement L S|≤longInjectivePhaseBudget L S := by
  have h (u : ℝ) (hu : u∈uIoc 0 S) :
      ‖Real.exp (-2*(S-u))*longInjectivePhaseComplement L u‖≤
        longInjectivePhaseBudget L S := by
    rw [uIoc_of_le hS] at hu
    have hExp : Real.exp (-2*(S-u))≤1 :=
      Real.exp_le_one_iff.mpr (by linarith only [hu.2])
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ 1*|longInjectivePhaseComplement L u| :=
        mul_le_mul_of_nonneg_right hExp (abs_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using longInjective_phase_complement_bound L S u ⟨hu.1.le,hu.2⟩
  have H := intervalIntegral.norm_integral_le_of_norm_le_const h
  exact ⟨by simpa [Real.norm_eq_abs,abs_of_nonneg hS,mul_comm] using H,
    longInjective_phase_complement_bound L S S ⟨hS,le_rfl⟩⟩

end
end JSP960.TrueFourCycle

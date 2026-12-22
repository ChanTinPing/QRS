module

public import TrueFourCycleEffectiveNonautonomousDyson
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set intervalIntegral
open scoped Interval
noncomputable section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem effective_ordered_dyson_factorial
    (right : Bool) (a : ℝ) (F f : ℝ→A)
    (hF : Continuous F) (hf : Continuous f) {C B : ℝ} (hC : 0≤C)
    (hFb : ∀ t, ‖F t‖≤C) (hfb : ∀ t, ‖f t‖≤B) (j : ℕ) (t : ℝ) :
    ‖orderedLinkDyson right a F f j t‖≤ B*C^j*|t-a|^j/(j.factorial:ℝ) := by
  induction j generalizing t with
  | zero => simpa [orderedLinkDyson] using hfb t
  | succ j ih =>
    let g := orderedLinkDyson right a F f j
    let V := fun s => if right then -(g s*F s) else -(F s*g s)
    let L := C*(B*C^j/(j.factorial:ℝ))
    have hg : Continuous g := orderedLinkDyson_continuous right a F f hF hf j
    have hV : Continuous V := by
      cases right
      · change Continuous (-(F * g))
        exact (hF.mul hg).neg
      · change Continuous (-(g * F))
        exact (hg.mul hF).neg
    have hLv : Continuous (fun s : ℝ => L*|s-a|^j) := by fun_prop
    have hVb (s : ℝ) : ‖V s‖≤L*|s-a|^j := by
      have h1 : ‖V s‖≤C*‖g s‖ := by
        cases right
        · simpa [V] using (norm_mul_le (F s) (g s)).trans
            (mul_le_mul_of_nonneg_right (hFb s) (norm_nonneg _))
        · simpa [V, mul_comm] using (norm_mul_le (g s) (F s)).trans
            (mul_le_mul_of_nonneg_left (hFb s) (norm_nonneg _))
      exact h1.trans ((mul_le_mul_of_nonneg_left (ih s) hC).trans_eq (by dsimp [L]; ring))
    calc
      _ = ‖∫ s in a..t,V s‖ := rfl
      _ ≤ ∫ s in Ι a t, ‖V s‖ := norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ s in Ι a t, L*|s-a|^j :=
        integral_mono_ae (hV.norm.intervalIntegrable a t).def' (hLv.intervalIntegrable a t).def'
          (Filter.Eventually.of_forall hVb)
      _ = _ := by
        rw [MeasureTheory.integral_const_mul,integral_pow_abs_sub_uIoc,Nat.factorial_succ,Nat.cast_mul,
          Nat.cast_succ,pow_succ C]
        dsimp [L]
        have hj : (j.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero j
        have hj' : (j:ℝ)+1≠0 := by positivity
        field_simp [hj,hj']

#print axioms effective_ordered_dyson_factorial
end
end JSP960.TrueFourCycle

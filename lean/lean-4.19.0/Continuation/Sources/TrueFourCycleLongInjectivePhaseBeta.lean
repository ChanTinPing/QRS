module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set
noncomputable section

def longInjectivePhaseTerm (k : ℕ) (t : ℝ) : ℝ := t^k/(Nat.factorial k:ℝ)

theorem longInjective_phase_primitive (k : ℕ) (t : ℝ) :
    HasDerivAt (longInjectivePhaseTerm (k+1)) (longInjectivePhaseTerm k t) t := by
  have hF : (Nat.factorial k:ℝ)≠0 := by exact_mod_cast (Nat.factorial_ne_zero k)
  have hp : HasDerivAt (fun x : ℝ => x^(k+1)) ((k+1:ℕ)*t^k) t := by
    change HasDerivAt (id ^ (k+1)) _ t
    simpa using (hasDerivAt_id t).pow (k+1)
  unfold longInjectivePhaseTerm
  convert hp.div_const (Nat.factorial (k+1):ℝ) using 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp [hF]

theorem longInjective_phase_term_continuous (k : ℕ) :
    Continuous (longInjectivePhaseTerm k) :=
  (continuous_id.pow _).div_const _

/-- Exact convolution for a retained shared trunk in phase time,
without a truncated-to-infinite-series limit. -/
theorem longInjective_phase_beta (S : ℝ) (k r : ℕ) :
    (∫ u in (0:ℝ)..S,longInjectivePhaseTerm k (S-u)*longInjectivePhaseTerm r u)=
      longInjectivePhaseTerm (k+r+1) S := by
  induction k generalizing r with
  | zero =>
    have H : (∫ u in (0:ℝ)..S,longInjectivePhaseTerm r u)=
        longInjectivePhaseTerm (r+1) S-longInjectivePhaseTerm (r+1) 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro u _
        exact longInjective_phase_primitive r u
      · exact (longInjective_phase_term_continuous r).intervalIntegrable _ _
    simpa [longInjectivePhaseTerm] using H
  | succ k hm =>
    let A (u : ℝ) := longInjectivePhaseTerm (k+1) (S-u)
    let B (u : ℝ) := longInjectivePhaseTerm (r+1) u
    have hA (u : ℝ) : HasDerivAt A (-longInjectivePhaseTerm k (S-u)) u := by
      have H := (longInjective_phase_primitive k (S-u)).comp u
        ((hasDerivAt_const u S).sub (hasDerivAt_id u))
      change HasDerivAt (longInjectivePhaseTerm (k+1) ∘ fun v => S-v) _ u
      simpa only [zero_sub,mul_neg,mul_one] using H
    have hI := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun u _=>hA u) (fun u _=>longInjective_phase_primitive r u)
      (((longInjective_phase_term_continuous k).comp (continuous_const.sub continuous_id)).neg.intervalIntegrable 0 S)
      ((longInjective_phase_term_continuous r).intervalIntegrable 0 S)
    have h0 : A S*B S-A 0*B 0=0 := by simp [A,B,longInjectivePhaseTerm]
    change (∫ u in (0:ℝ)..S,A u*longInjectivePhaseTerm r u)=
      A S*B S-A 0*B 0-∫ u in (0:ℝ)..S,(-longInjectivePhaseTerm k (S-u))*B u at hI
    simp only [h0,neg_mul,intervalIntegral.integral_neg,zero_sub,neg_neg,B] at hI
    rw [hI,hm]
    congr 1
    omega

end
end JSP960.TrueFourCycle

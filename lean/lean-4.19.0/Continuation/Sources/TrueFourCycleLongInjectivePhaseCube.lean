module

public import TrueFourCycleLongInjectivePhaseForkAtom
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section

def longInjectiveSignedPhaseAtom (S : ℝ) (k a b : ℕ) : ℝ :=
  (-1:ℝ)^(k+1+a+b)*2^k*((a+b).choose a:ℝ)*
    longInjectivePhaseTerm (k+(a+b)+1) S

/-- Exact homogeneous finite cube after extending a triangular
retained roster by separately paid factorial terms. All signs
remain inside the same-time trunk and arm sums. -/
theorem longInjective_phase_signed_cube (S : ℝ) (K J L : ℕ) (hL : L≤J) :
    (∑ k∈range (K+1),∑ a∈range (J+1),∑ b∈range (J+1),
      (if L<a ∨ L<b then longInjectiveSignedPhaseAtom S k a b else 0)) =
      -(∫ u in (0:ℝ)..S,
        (longInjectiveAlternatingPhase K (2*(S-u)))*
        (longInjectiveAlternatingPhase J u^2-longInjectiveAlternatingPhase L u^2)) := by
  classical
  let F (k a b : ℕ) (u : ℝ) :=
    if L<a ∨ L<b then ((-2:ℝ)^k*longInjectivePhaseTerm k (S-u))*
      (longInjectivePhaseTerm a (-u)*longInjectivePhaseTerm b (-u)) else 0
  have hContinuous (k a b : ℕ) : Continuous (F k a b) := by
    by_cases h : L<a∨L<b
    · simp only [F,h,if_true]
      exact (continuous_const.mul ((longInjective_phase_term_continuous k).comp
        (continuous_const.sub continuous_id))).mul
        (((longInjective_phase_term_continuous a).comp continuous_id.neg).mul
          ((longInjective_phase_term_continuous b).comp continuous_id.neg))
    · simp only [F,h,if_false]
      exact continuous_const
  have hInt (k a b : ℕ) : IntervalIntegrable (F k a b) volume 0 S :=
    (hContinuous k a b).intervalIntegrable _ _
  have hP (k a b : ℕ) :
      (if L<a ∨ L<b then longInjectiveSignedPhaseAtom S k a b else 0) =
          -(∫ u in (0:ℝ)..S,F k a b u) := by
    by_cases H : L<a∨L<b
    · simpa [longInjectiveSignedPhaseAtom,F,H] using longInjective_phase_shared_fork_atom S k a b
    · simp [F,H]
  have hFold (u : ℝ) :
      (∑ k∈range (K+1),∑ a∈range (J+1),∑ b∈range (J+1),F k a b u) =
      longInjectiveAlternatingPhase K (2*(S-u))*
        (longInjectiveAlternatingPhase J u^2-longInjectiveAlternatingPhase L u^2) := by
    have hh (k a b : ℕ) : F k a b u =
      ((-2:ℝ)^k*longInjectivePhaseTerm k (S-u))*
        (if L<a ∨ L<b then longInjectivePhaseTerm a (-u)*longInjectivePhaseTerm b (-u) else 0) := by
      simp only [F,mul_ite,mul_zero]
    simp_rw [hh,←Finset.mul_sum,longInjective_phase_rectangle_exact J L hL u,←Finset.sum_mul]
    congr 1
    unfold longInjectiveAlternatingPhase
    apply sum_congr rfl
    intro k _
    unfold longInjectivePhaseTerm
    rw [show -(2*(S-u))=(-2:ℝ)*(S-u) by ring,mul_pow,mul_div_assoc]
  simp_rw [hP,Finset.sum_neg_distrib]
  simp_rw [←hFold]
  congr 1
  rw [intervalIntegral.integral_finset_sum]
  · apply sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_finset_sum]
    · exact sum_congr rfl (fun a _=> (intervalIntegral.integral_finset_sum (fun b _=>hInt k a b)).symm)
    · intro a _
      exact (continuous_finset_sum _ (fun b _=>hContinuous k a b)).intervalIntegrable _ _
  · intro k _
    exact (continuous_finset_sum _ (fun a _=>
      continuous_finset_sum _ (fun b _=>hContinuous k a b))).intervalIntegrable _ _

#print axioms longInjective_phase_signed_cube
end
end JSP960.TrueFourCycle

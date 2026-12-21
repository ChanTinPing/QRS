module

public import TrueFourCycleLongInjectiveActualPhaseFold
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section

def longInjectiveFiniteBand (K J L r : ℕ) (S : ℝ) : ℝ :=
  ∑ k∈range (K+1),∑ a∈range (J+1),∑ b∈range (J+1),
    (if r≤k ∧ (L<a∨L<b) then longInjectiveSignedPhaseAtom S k a b else 0)

/-- The actual lower truncation r concerns the shared trunk, not
either arm. The omitted homogeneous part is exactly a finite short
trunk polynomial on the same signed rectangle complement. -/
theorem longInjective_finite_band_exact
    (K J L r : ℕ) (S : ℝ) (hr : 1≤r) (hrK : r≤K+1) (hL : L≤J) :
    longInjectiveFiniteBand K J L r S =
      -(∫ u in (0:ℝ)..S,
        (longInjectiveAlternatingPhase K (2*(S-u))-
          longInjectiveAlternatingPhase (r-1) (2*(S-u)))*
        (longInjectiveAlternatingPhase J u^2-longInjectiveAlternatingPhase L u^2)) := by
  let Q (k : ℕ) := ∑ a∈range (J+1),∑ b∈range (J+1),
    (if L<a∨L<b then longInjectiveSignedPhaseAtom S k a b else 0)
  have hSplit : longInjectiveFiniteBand K J L r S =
      (∑ k∈range (K+1),Q k)-(∑ k∈range r,Q k) := by
    have hP (k : ℕ) :
        (∑ a∈range (J+1),∑ b∈range (J+1),
          (if r≤k ∧ (L<a∨L<b) then longInjectiveSignedPhaseAtom S k a b else 0)) =
        Q k-(if k<r then Q k else 0) := by
      by_cases h : r≤k
      · simp [h,Q,not_lt_of_ge h]
      · simp [h,Q,Nat.lt_of_not_ge h]
    have hFilter : (range (K+1)).filter (fun k=>k<r)=range r := by
      ext k
      simp only [mem_filter,mem_range]
      omega
    simp only [longInjectiveFiniteBand,hP,sum_sub_distrib]
    rw [←sum_filter,hFilter]
  rw [hSplit,show range r=range (r-1+1) from congrArg range (by omega)]
  have HA := longInjective_phase_signed_cube S K J L hL
  have HB := longInjective_phase_signed_cube S (r-1) J L hL
  change (∑ k∈range (K+1),Q k)=_ at HA
  change (∑ k∈range (r-1+1),Q k)=_ at HB
  rw [HA,HB]
  let P (c : ℕ) (u : ℝ) := longInjectiveAlternatingPhase c (2*(S-u))*
    (longInjectiveAlternatingPhase J u^2-longInjectiveAlternatingPhase L u^2)
  have hPoly (J : ℕ) : Continuous (longInjectiveAlternatingPhase J) :=
    by
      unfold longInjectiveAlternatingPhase
      apply continuous_finset_sum
      intro i _
      exact (longInjective_phase_term_continuous i).comp continuous_id.neg
  have hP (c : ℕ) : IntervalIntegrable (P c) volume 0 S :=
    (((hPoly c).comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
      (((hPoly J).pow 2).sub ((hPoly L).pow 2))).intervalIntegrable _ _
  change -(∫ u in (0:ℝ)..S,P K u)- -(∫ u in (0:ℝ)..S,P (r-1) u) = _
  rw [neg_sub_neg,←intervalIntegral.integral_sub (hP (r-1)) (hP K),
    ←intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro u _
  unfold P
  ring

end
end JSP960.TrueFourCycle

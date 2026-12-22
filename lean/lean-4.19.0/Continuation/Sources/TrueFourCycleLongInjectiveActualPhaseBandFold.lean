module

public import TrueFourCycleLongInjectiveActualCellPhase
public import TrueFourCycleLongInjectivePhaseBandPrincipal
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory
open scoped Classical BigOperators
noncomputable section

/-- Sum of the literal long retained shape band, once fixed-shape
physical calibration is provided. This keeps the triangular depth
guard, the rectangular short exclusion, and the two errors separate. -/
theorem longInjective_actual_phase_band_fold
    (S : ℝ) (hS : 0≤S) (K J L B r : ℕ) (hL : L≤J) (hr : 1≤r) (hrK : r≤K+1)
    (α ε δ : ℝ) (hα : 0≤α) (hε : 0≤ε) (hε₁ : ε≤1) (hδ : 0≤δ)
    (hK : (1/2:ℝ)^(K+1)*Real.exp (4*S)≤ε)
    (hJ : (1/2:ℝ)^(J+1)*Real.exp (2*S)≤ε)
    (F : ℕ→ℕ→ℕ→ℝ)
    (hF : ∀ k≤K,r≤k→∀ a≤J,∀ b≤J,(L<a∨L<b)→k+1+a+b≤B→
      |F k a b-α*longInjectiveSignedPhaseAtom S k a b|≤δ*α*|longInjectiveSignedPhaseAtom S k a b|) :
    |∑ k∈range (K+1),∑ a∈range (J+1),∑ b∈range (J+1),
      (if r≤k ∧ (L<a∨L<b) ∧ k+1+a+b≤B then F k a b else 0)|≤
      α*(S*(1+ε+(r:ℝ)*(1+2*S)^r)*(longInjectivePhaseBudget L S+3*ε)
        +(1/2:ℝ)^B*((2*S)*Real.exp (4*S))+δ*(S*Real.exp (2*S))) := by
  let M := longInjectiveSignedPhaseAtom S
  let A (k a b : ℕ) := r≤k ∧ (L<a∨L<b) ∧ k+1+a+b≤B
  let X (k a b : ℕ) := if A k a b then F k a b else 0
  let Y (k a b : ℕ) := if A k a b then α*M k a b else 0
  let Z (k a b : ℕ) := if r≤k ∧ (L<a∨L<b) then α*M k a b else 0
  let s (H : ℕ→ℕ→ℕ→ℝ) := ∑ k∈range (K+1),∑ a∈range (J+1),∑ b∈range (J+1),H k a b
  have hAbs (H : ℕ→ℕ→ℕ→ℝ) : |s H|≤s (fun k a b=>|H k a b|) := by
    unfold s
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact sum_le_sum fun k _=>(abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun a _=>abs_sum_le_sum_abs _ _)
  have hSub (H H' : ℕ→ℕ→ℕ→ℝ) : s H-s H'=s (fun k a b=>H k a b-H' k a b) := by
    simp only [s,sum_sub_distrib]
  have hMul (c : ℝ) (H : ℕ→ℕ→ℕ→ℝ) : s (fun k a b=>c*H k a b)=c*s H := by
    simp only [s,mul_sum]
  have hXY : |s X-s Y|≤δ*α*(S*Real.exp (2*S)) := by
    rw [hSub]
    refine (hAbs _).trans ?_
    have H : s (fun k a b=>|X k a b-Y k a b|)≤s (fun k a b=>δ*α*|M k a b|) := by
      apply sum_le_sum
      intro k hk
      apply sum_le_sum
      intro a ha
      apply sum_le_sum
      intro b hb
      by_cases H : A k a b
      · simp only [X,Y,H,ite_true]
        exact hF k (Nat.le_of_lt_succ (mem_range.mp hk)) H.1 a (Nat.le_of_lt_succ (mem_range.mp ha))
          b (Nat.le_of_lt_succ (mem_range.mp hb)) H.2.1 H.2.2
      · simp only [X,Y,H,ite_false,sub_self,abs_zero]
        positivity
    refine H.trans ?_
    rw [hMul]
    exact mul_le_mul_of_nonneg_left (longInjective_positive_cube_budget S hS K J) (by positivity)
  have hYZ : |s Y-s Z|≤α*((1/2:ℝ)^B*((2*S)*Real.exp (4*S))) := by
    rw [hSub]
    refine (hAbs _).trans ?_
    have H : s (fun k a b=>|Y k a b-Z k a b|)≤s (fun k a b=>
        α*(if B<k+1+a+b then |M k a b| else 0)) := by
      apply sum_le_sum
      intro k _
      apply sum_le_sum
      intro a _
      apply sum_le_sum
      intro b _
      by_cases hr : r≤k <;> by_cases hL : L<a∨L<b <;> by_cases hp : k+1+a+b≤B
      all_goals simp [Y,Z,A,hr,hL,hp,show B<k+1+a+b↔¬k+1+a+b≤B by omega,abs_mul,abs_of_nonneg hα]
      all_goals positivity
    refine H.trans ?_
    rw [hMul]
    exact mul_le_mul_of_nonneg_left (longInjective_phase_triangular_tail S hS K J B) hα
  have hZ : |s Z|≤α*(S*(1+ε+(r:ℝ)*(1+2*S)^r)*(longInjectivePhaseBudget L S+3*ε)) := by
    have H : s Z=α*s (fun k a b=>if r≤k ∧ (L<a∨L<b) then M k a b else 0) := by
      rw [←hMul]
      simp only [Z,mul_ite,mul_zero]
    rw [H,abs_mul,abs_of_nonneg hα]
    exact mul_le_mul_of_nonneg_left (longInjective_phase_band_principal S hS K J L r hr hrK hL ε hε hε₁ hK hJ) hα
  change |s X|≤_
  rw [show s X=(s X-s Y)+(s Y-s Z)+s Z by ring]
  exact ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans
    ((add_le_add (add_le_add hXY hYZ) hZ).trans_eq (by ring))

end
end JSP960.TrueFourCycle

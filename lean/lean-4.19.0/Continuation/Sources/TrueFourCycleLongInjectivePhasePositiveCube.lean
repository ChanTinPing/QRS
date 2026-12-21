module

public import TrueFourCycleLongInjectivePhaseCube
public import TrueFourCycleLongInjectivePhaseTaylorTail
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped BigOperators
noncomputable section

theorem longInjective_phase_positive_partial (J : ℕ) (u : ℝ) (hu : 0≤u) :
    (∑ k∈range (J+1),longInjectivePhaseTerm k u)≤Real.exp u := by
  have H := longInjective_hasSum_phase_term u
  rw [←H.tsum_eq]
  exact H.summable.sum_le_tsum _ (fun k _=>by unfold longInjectivePhaseTerm; positivity)

theorem longInjective_phase_atom_abs (S : ℝ) (hS : 0≤S) (k a b : ℕ) :
    |longInjectiveSignedPhaseAtom S k a b|=2^k*((a+b).choose a:ℝ)*
      longInjectivePhaseTerm (k+(a+b)+1) S := by
  simp [longInjectiveSignedPhaseAtom,abs_mul,abs_pow,longInjectivePhaseTerm,
    abs_div,abs_of_nonneg hS,abs_of_nonneg (show 0≤(2:ℝ) by norm_num),
    abs_of_nonneg (by positivity : (0:ℝ)≤Nat.choose (a+b) a),
    abs_of_nonneg (by positivity : (0:ℝ)≤Nat.factorial (k+(a+b)+1))]

theorem longInjective_phase_atom_positive_integral (S : ℝ) (hS : 0≤S) (k a b : ℕ) :
    |longInjectiveSignedPhaseAtom S k a b|=
      ∫ u in (0:ℝ)..S,longInjectivePhaseTerm k (2*(S-u))*
        (longInjectivePhaseTerm a u*longInjectivePhaseTerm b u) := by
  rw [longInjective_phase_atom_abs S hS,
      show (fun u=>longInjectivePhaseTerm k (2*(S-u))*
        (longInjectivePhaseTerm a u*longInjectivePhaseTerm b u)) =
       fun u=> (2^k*((a+b).choose a:ℝ))*
        (longInjectivePhaseTerm k (S-u)*longInjectivePhaseTerm (a+b) u) by
          funext u
          rw [longInjective_phase_term_product]
          unfold longInjectivePhaseTerm
          rw [mul_pow]
          ring]
  rw [intervalIntegral.integral_const_mul,longInjective_phase_beta]

/-- Pay both sides of the split at the same integration coordinate:
`exp(2(S-u)) * exp(u)^2 = exp(2S)`, never two independent
whole-horizon suprema. -/
theorem longInjective_positive_cube_budget (S : ℝ) (hS : 0≤S) (K J : ℕ) :
    (∑ k∈range (K+1),∑ a∈range (J+1),∑ b∈range (J+1),
      |longInjectiveSignedPhaseAtom S k a b|)≤S*Real.exp (2*S) := by
  let F (k a b : ℕ) (u : ℝ) := longInjectivePhaseTerm k (2*(S-u))*
    (longInjectivePhaseTerm a u*longInjectivePhaseTerm b u)
  have hContinuous (k a b : ℕ) : Continuous (F k a b) :=
    ((longInjective_phase_term_continuous k).comp
      (continuous_const.mul (continuous_const.sub continuous_id))).mul
      ((longInjective_phase_term_continuous a).mul (longInjective_phase_term_continuous b))
  have hSum :
      (∑ k∈range (K+1),∑ a∈range (J+1),∑ b∈range (J+1),|longInjectiveSignedPhaseAtom S k a b|) =
      ∫ u in (0:ℝ)..S,∑ k∈range (K+1),∑ a∈range (J+1),∑ b∈range (J+1),F k a b u := by
    simp_rw [longInjective_phase_atom_positive_integral S hS]
    rw [intervalIntegral.integral_finset_sum]
    · apply sum_congr rfl
      intro k _
      rw [intervalIntegral.integral_finset_sum]
      · exact sum_congr rfl (fun a _=> (intervalIntegral.integral_finset_sum
          (fun b _=> (hContinuous k a b).intervalIntegrable _ _)).symm)
      · intro a _
        exact (continuous_finset_sum _ (fun b _=>hContinuous k a b)).intervalIntegrable _ _
    · intro k _
      exact (continuous_finset_sum _ (fun a _=>
        continuous_finset_sum _ (fun b _=>hContinuous k a b))).intervalIntegrable _ _
  rw [hSum]
  have hBound (u : ℝ) (hu : u∈Set.uIoc 0 S) :
      ‖∑ k∈range (K+1),∑ a∈range (J+1),∑ b∈range (J+1),F k a b u‖≤Real.exp (2*S) := by
    rw [Set.uIoc_of_le hS] at hu
    have hT₁ (k : ℕ) : 0≤longInjectivePhaseTerm k (2*(S-u)) := by
      unfold longInjectivePhaseTerm
      exact div_nonneg (pow_nonneg (by linarith only [hu.2]) _) (by positivity)
    have hT₂ (a : ℕ) : 0≤longInjectivePhaseTerm a u := by
      unfold longInjectivePhaseTerm
      exact div_nonneg (pow_nonneg hu.1.le _) (by positivity)
    have hProd :
        (∑ k∈range (K+1),∑ a∈range (J+1),∑ b∈range (J+1),F k a b u) =
        (∑ k∈range (K+1),longInjectivePhaseTerm k (2*(S-u)))*
          (∑ a∈range (J+1),longInjectivePhaseTerm a u)^2 := by
      simp_rw [F,←Finset.mul_sum,←Finset.sum_mul,pow_two]
    rw [hProd,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
      (sum_nonneg (fun k _=>hT₁ k)) (sq_nonneg _))]
    calc
      _ ≤ Real.exp (2*(S-u))*(Real.exp u)^2 := by
        apply mul_le_mul
        · exact longInjective_phase_positive_partial K _ (by linarith only [hu.2])
        · exact pow_le_pow_left₀ (sum_nonneg (fun a _=>hT₂ a))
            (longInjective_phase_positive_partial J u hu.1.le) _
        · exact sq_nonneg _
        · exact (Real.exp_pos _).le
      _ = _ := by rw [pow_two,←Real.exp_add,←Real.exp_add]; congr 1; ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hBound
  have h' := le_abs_self (∫ u in (0:ℝ)..S,∑ k∈range (K+1),∑ a∈range (J+1),∑ b∈range (J+1),F k a b u)
  exact h'.trans (by simpa [Real.norm_eq_abs,abs_of_nonneg hS,mul_comm] using h)

end
end JSP960.TrueFourCycle

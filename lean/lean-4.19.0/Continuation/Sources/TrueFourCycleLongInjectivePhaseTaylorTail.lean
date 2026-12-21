module

public import TrueFourCycleLongInjectivePhaseSignedBudget
public import Mathlib.Analysis.Normed.Algebra.Exponential
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset Filter
open scoped BigOperators
noncomputable section

theorem longInjective_hasSum_phase_term (u : ℝ) :
    HasSum (fun n : ℕ=>longInjectivePhaseTerm n u) (Real.exp u) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp ℝ u

theorem longInjective_phase_taylor_tail (J : ℕ) (u : ℝ) (hu : 0≤u) :
    |Real.exp (-u)-longInjectiveAlternatingPhase J u|≤
      (1/2:ℝ)^(J+1)*Real.exp (2*u) := by
  let A (j : ℕ) := longInjectivePhaseTerm j (-u)
  let B (j : ℕ) := longInjectivePhaseTerm j u
  let C (j : ℕ) := longInjectivePhaseTerm j (2*u)
  let L := J+1
  have hA := longInjective_hasSum_phase_term (-u)
  have hB := longInjective_hasSum_phase_term u
  have hC := longInjective_hasSum_phase_term (2*u)
  have hB' := (summable_nat_add_iff L).2 hB.summable
  have hC' := (summable_nat_add_iff L).2 hC.summable
  have hNorm (j : ℕ) : ‖A (j+L)‖=B (j+L) := by
    simp [A,B,longInjectivePhaseTerm,Real.norm_eq_abs,abs_div,abs_pow,abs_of_nonneg,
      hu,Nat.cast_nonneg]
  have hAbs : Summable (fun j=>‖A (j+L)‖) := by simpa only [hNorm] using hB'
  have hSplit := hA.summable.sum_add_tsum_nat_add L
  rw [hA.tsum_eq] at hSplit
  change (∑ j∈range L,A j)+(∑' j,A (j+L))=Real.exp (-u) at hSplit
  have hT : Real.exp (-u)-longInjectiveAlternatingPhase J u=∑' j,A (j+L) := by
    unfold longInjectiveAlternatingPhase
    change Real.exp (-u)-(∑ j∈range L,A j)=_
    linarith only [hSplit]
  rw [hT,←Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hAbs).trans ?_
  simp only [hNorm]
  have hEC := hC.summable.sum_add_tsum_nat_add L
  rw [hC.tsum_eq] at hEC
  change (∑ j∈range L,C j)+(∑' j,C (j+L))=Real.exp (2*u) at hEC
  have hEC' : (∑' j,C (j+L))≤Real.exp (2*u) := by
    have hN : 0≤∑ j∈range L,C j := sum_nonneg (fun i _=>by unfold C longInjectivePhaseTerm; positivity)
    linarith
  calc
    _ ≤ ∑' j,(1/2:ℝ)^L * C (j+L) := by
      apply hB'.tsum_le_tsum _ (hC'.mul_left _)
      intro j
      have hh : B (j+L)=(1/2:ℝ)^(j+L)*C (j+L) := by
        unfold B C longInjectivePhaseTerm
        rw [←mul_div_assoc,←mul_pow,show (1/2:ℝ)*(2*u)=u by ring]
      change B (j+L) ≤ (1/2:ℝ)^L*C (j+L)
      rw [hh]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
        (by unfold C longInjectivePhaseTerm; positivity)
    _ = (1/2:ℝ)^L*(∑' j,C (j+L)) := by rw [tsum_mul_left]
    _ ≤ _ := mul_le_mul_of_nonneg_left hEC' (by positivity)

end
end JSP960.TrueFourCycle

module

public import TrueFourCycleIndependentOffShortNativeExactIntegratedTail
public import TrueFourCycleIndependentOffShortTerminalConeIndex
public import TrueFourCycleIndependentOffShortAllPortCompletion
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalInvariants
open scoped Classical BigOperators Topology
noncomputable section

/-- Exact geometric filter transport, inside the weighted sum itself.
This does not discard terms with a zero-length local suffix. -/
theorem off_short_sum_native_terminal_filter (A : Finset DegreeGateHostMarkedObject)
    (j j' : Edge) (F : DegreeGateHostMarkedObject → ℝ)
    (hNe : ∀ z∈A,z.2.1.1 ≠ z.2.1.2) :
    (∑ z∈A.filter (fun z=>
      ¬DegreeGateClockCone (z.2.1.1,z.2.2) (z.2.1.2,z.2.2) ∧
      ¬DegreeGateClockCone (z.2.1.2,z.2.2) (z.2.1.1,z.2.2)), F z) =
    ∑ z∈A.filter (fun z=>
      ¬DegreeGateSharedIndex (z.2.1.1++[(z.2.2,j)]) z.2.1.2 z.2.1.1.length ∧
      ¬DegreeGateSharedIndex (z.2.1.2++[(z.2.2,j')]) z.2.1.1 z.2.1.2.length),F z := by
  congr 1
  ext z
  simp only [Finset.mem_filter]
  exact and_congr_right fun hA=>off_short_terminal_nonnested_iff
    z.2.1.1 z.2.1.2 z.2.2 j j' (hNe z hA)

/-- A signed row sum must be formed *before* applying the maximum
gradient bound. No pointwise sign is imposed on the raw coefficients. -/
theorem off_short_native_signed_row_gradient
    (N d : ℕ) (G : Graph) (A : Finset DegreeGateHostMarkedObject)
    (E : Finset Edge) (grad : Edge→ℝ) (b c m : ℝ)
    (hC : 0≤c) (hm : 0 < m)
    (hLive : m≤((liveProposals (physicalCompleteOffers N) G).card:ℝ))
    (hRow : ∀ z∈A,z.1∈E) (hGrad : ∀ e∈E,|grad e|≤c) :
    |offNativeRetainedDialScore N d G A grad b| ≤
      (2*c/m) * ∑ e∈E, |∑ z ∈ A.filter (fun z=>z.1=e),
        degreeGateNativeMarkedCoefficient N d G 1 b z| := by
  let F (z : DegreeGateHostMarkedObject) := degreeGateNativeMarkedCoefficient N d G 1 b z
  let R (e : Edge) := ∑ z∈A.filter (fun z=>z.1=e),F z
  have hSwap : (∑ e∈E,grad e*R e)=∑ z∈A,grad z.1*F z := by
    simp only [R,Finset.mul_sum,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z hz
    simp [hRow z hz,eq_comm]
  have hBound : |∑ e∈E,grad e*R e| ≤ c*(∑ e∈E,|R e|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun e he=>by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hGrad e he) (abs_nonneg _)
  unfold offNativeRetainedDialScore
  change |(2*(∑ z∈A,grad z.1*F z))/ _| ≤ (2*c/m)*∑ e∈E,|R e|
  rw [←hSwap,abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
    abs_of_nonneg (hm.le.trans hLive)]
  calc
    _ ≤ (2*(c*(∑ e∈E,|R e|)))/((liveProposals (physicalCompleteOffers N) G).card:ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBound (by norm_num)) (hm.le.trans hLive)
    _ ≤ (2*(c*(∑ e∈E,|R e|)))/m :=
      div_le_div_of_nonneg_left (by positivity) hm hLive
    _ = _ := by ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
module

public import TerminalEdgeMassNativePrefixHilbertDuhamel
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set Finset MeasureTheory intervalIntegral NormedSpace
open scoped BigOperators Classical
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

def degreeGateLinearConvolution (A : V→L[ℝ] V) (F : ℝ→V) (t : ℝ) : V :=
  ∫ s in (0:ℝ)..t,(exp ((t-s) • A)) (F s)

theorem degree_gate_linear_convolution_deriv (A : V→L[ℝ] V) (F : ℝ→V) (hF : Continuous F) (s : ℝ) :
    HasDerivAt (degreeGateLinearConvolution A F) (A (degreeGateLinearConvolution A F s)+F s) s := by
  let +nondep : NormedAlgebra ℚ (V →L[ℝ] V) := NormedAlgebra.restrictScalars ℚ ℝ _
  let G (t : ℝ) := (exp ((-t) • A)) (F t)
  let V₀ (t : ℝ) := ∫ u in (0:ℝ)..t,G u
  let U (t : ℝ) := exp (t • A)
  have hG : Continuous G :=
    (exp_continuous.comp (continuous_id.neg.smul continuous_const)).clm_apply hF
  have hId (t u : ℝ) : U t * exp ((-u) • A) = exp ((t-u) • A) := by
    dsimp only [U]
    rw [sub_eq_add_neg,add_smul]
    exact (exp_add_of_commute (((Commute.refl A).smul_left t).smul_right (-u))).symm
  have hFact (t : ℝ) : degreeGateLinearConvolution A F t=U t (V₀ t) := by
    unfold degreeGateLinearConvolution V₀
    rw [←ContinuousLinearMap.intervalIntegral_comp_comm _ (hG.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro u _
    change (exp ((t-u) • A)) (F u) = U t (G u)
    rw [show U t (G u)=(U t*exp ((-u) • A)) (F u) by rfl,hId]
  have hInt : HasDerivAt V₀ (G s) s :=
    integral_hasDerivAt_right (hG.intervalIntegrable _ _)
      hG.aestronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  have hU : HasDerivAt U (U s*A) s := by
    simpa only [U] using hasDerivAt_exp_smul_const A s
  have hEq : U s (G s)=F s := by
    rw [show U s (G s)=(U s*exp ((-s) • A)) (F s) by rfl,hId,sub_self,zero_smul,exp_zero]
    rfl
  have hsA : U s*A=A*U s := ((Commute.refl A).smul_right s).exp_right.eq.symm
  have H := hU.clm_apply hInt
  rw [hsA,show (A*U s) (V₀ s) = A (U s (V₀ s)) by rfl,←hFact,hEq] at H
  exact H.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t=>hFact t))

#print axioms degree_gate_linear_convolution_deriv
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

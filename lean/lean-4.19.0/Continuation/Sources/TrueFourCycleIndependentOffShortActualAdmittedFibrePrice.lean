module

public import TrueFourCycleIndependentOffShortActualAdmittedFibreEquiv
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators Interval
noncomputable section

/-- Specialization of the weighted estimator to the concrete native
admission equivalence, not a user-supplied local/trunk map. -/
theorem off_short_actual_admitted_fibre_price
    (N d k a b : ℕ) (G : Graph) (T : Finset Offer) (e : Edge) (τ : Offer)
    (H : DegreeGateWord→DegreeGateWord→Prop) (h dial η C : ℝ)
    (hh : 0<h) (hη : 0≤η) :
    let X := offShortNativeRawFibre k (fun W V=>offShortOriginalAdmitted T e d k τ W V ∧ H W V)
    let Y := {D : OffShortRawParts // D.earlier.length=k ∧ offShortLocalAdmitted T e d τ D ∧
      H D.leftWord D.rightWord}
    ∀ [Fintype X] [Fintype Y],
    let S := degreeGateNormHorizon h
    let q := degreeGateModelQ h 1
    let M := q*degreeGateForkMass h a b (k+1) 1
    (∀ z : X,
      |degreeGateNativeMarkedCoefficient N d G 1 dial (e,z.val,τ)-
        (-1:ℝ)^(k+1+a+b)*M|≤η*M) →
    (Fintype.card X:ℝ)*M≤C →
    |(∑ z : X,degreeGateNativeMarkedCoefficient N d G 1 dial (e,z.val,τ)) -
      q*((Fintype.card Y:ℝ)*(h^(k+1+a+b))⁻¹)*
      (((-((-1:ℝ)^k))*((-1:ℝ)^(a+b))*((a+b).choose a:ℝ))*
        ∫ u in (0:ℝ)..S,offFreshDividedPower k (S-u)*offFreshDividedPower (a+b) u)|≤η*C := by
  intro X Y I₁ I₂ S q M hRel hC
  let E : X ≃ Y := offShortActualAdmittedFibreEquiv T e d k τ H
  let F (z : X) := degreeGateNativeMarkedCoefficient N d G 1 dial (e,z.val,τ)
  let v (_z : Y) := (h^(k+1+a+b))⁻¹
  have hF (z : X) : |F z-q*v (E z)*
      ((-1:ℝ)^(k+1+a+b)*h^(k+1+a+b)*degreeGateForkMass h a b (k+1) 1)|≤η*M := by
    convert hRel z using 2
    unfold v M
    field_simp [hh.ne']
    ring
  have hBound := off_short_original_weighted_fibre_debt E F (fun _=>M) v h q η C hh hη k a b
    hF (by simpa using hC)
  simpa [F,v] using hBound

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

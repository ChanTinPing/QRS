module

public import TrueFourCycleIndependentOffShortDecoratedTrunkEquiv
public import TrueFourCycleIndependentOffNativeRetainedNumeric
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set JSP960.TrueFourCycle
open scoped Classical BigOperators Interval
noncomputable section

/-- Weighted finite native coefficients, not merely a cardinal
identity. Retain exact local/fibre weight and price native relative
error before unrestricted extension at the same host. -/
theorem off_short_original_weighted_fibre_debt
    {X Y : Type*} [Fintype X] [Fintype Y]
    (E : X ≃ Y) (actual mass : X→ℝ) (weight : Y→ℝ)
    (h q η B : ℝ) (hh : 0<h) (hη : 0≤η) (k a b : ℕ) :
    let S := degreeGateNormHorizon h
    (∀ x, |actual x-
      q*weight (E x)*((-1:ℝ)^(k+1+a+b)*h^(k+1+a+b)*degreeGateForkMass h a b (k+1) 1)|≤
      η*mass x) →
    (∑ x,mass x)≤B →
    |(∑ x,actual x)-q*(∑ y,weight y)*
      ((-((-1:ℝ)^k)*(-1:ℝ)^(a+b)*((a+b).choose a:ℝ)) *
       ∫ u in (0:ℝ)..S,offFreshDividedPower k (S-u)*offFreshDividedPower (a+b) u)|≤η*B := by
  intro S hRel hMass
  let lead (x : X) := q*weight (E x)*((-1:ℝ)^(k+1+a+b)*h^(k+1+a+b)*
    degreeGateForkMass h a b (k+1) 1)
  have hEq := off_short_clock_glue_retained_fibre E weight lead h q hh k a b (fun _=>rfl)
  dsimp only [S]
  rw [←hEq]
  exact off_short_relative_native_debt Finset.univ actual lead mass η B hη hMass
    (fun x _=>hRel x)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

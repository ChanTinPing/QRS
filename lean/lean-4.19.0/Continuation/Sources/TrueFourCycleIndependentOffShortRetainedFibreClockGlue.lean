module

public import TrueFourCycleIndependentOffShortTrunkClockGlue
public import TrueFourCycleIndependentOffShortNativeRelativeDebt
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set JSP960.TrueFourCycle
open scoped Classical BigOperators Interval
noncomputable section

/-- Glue a retained native cell into its exact local-pattern/trunk
fibres. The supplied decoder is an equivalence of the admitted
physical rosters, not a cardinal relaxation or independence
assumption. The local arm degrees are fixed in this particular cell. -/
theorem off_short_clock_glue_retained_fibre
    {X Y : Type*} [Fintype X] [Fintype Y]
    (E : X ≃ Y) (weight : Y→ℝ) (σ : X→ℝ)
    (h q : ℝ) (hh : 0<h) (k a b : ℕ) :
    let S := degreeGateNormHorizon h
    (∀ x, σ x = q*weight (E x)*((-1:ℝ)^(k+1+a+b)*h^(k+1+a+b)*
      degreeGateForkMass h a b (k+1) 1)) →
    (∑ x,σ x) = q*(∑ y,weight y) *
      (((-((-1:ℝ)^k))*((-1:ℝ)^(a+b))*((a+b).choose a:ℝ)) *
        ∫ u in (0:ℝ)..S,offFreshDividedPower k (S-u)*offFreshDividedPower (a+b) u) := by
  intro S hEach
  simp_rw [hEach,off_short_clock_glue_signed h hh k a b]
  rw [←Finset.sum_mul,←Finset.mul_sum,E.sum_comp weight]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

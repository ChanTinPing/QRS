module

public import TrueFourCycleIndependentOffShortTrunkClockGlue
public import TrueFourCycleIndependentOffShortDecoratedTrunkPower
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset MeasureTheory intervalIntegral JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical BigOperators Interval
noncomputable section

/-- Transfer the whole finite unrestricted roster into one signed
trunk integral. The weight of a local port depends on its full chart,
not just the physical pivot. No absolute values are taken. -/
theorem off_short_finite_port_negative_kernel
    {P : Type*} (A : Finset P) (a b : P→ℕ) (w : P→ℝ)
    (G : Graph) (T : Finset Offer) (hw : ∀ τ∈T,Eligible G τ)
    (loc : P → CutEdge G) (e : CutEdge G) (J : ℕ) (h : ℝ) (hh : 0<h) :
    let S := degreeGateNormHorizon h
    let C := physicalTransition G T hw h
    (∑ p∈A, ∑ k∈range J,
      (w p*offShortDecoratedTrunkNumerator G T hw (Pi.single (loc p) 1) k e) *
        (-1:ℝ)^(k+1+a p+b p)*degreeGateForkMass h (a p) (b p) (k+1) 1)
      = -(∑ p∈A,∑ k∈range J, ∫ u in (0:ℝ)..S,
        ((C^k) (Pi.single (loc p) 1) e) *
        ((-1:ℝ)^k * offFreshDividedPower k (S-u)) *
        (w p*h⁻¹^(1+a p+b p)*(-1:ℝ)^(a p+b p)*
          ((a p+b p).choose (a p):ℝ)*offFreshDividedPower (a p+b p) u)) := by
  intro S C
  simp only [Finset.sum_neg_distrib.symm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro k _
  let M := degreeGateForkMass h (a p) (b p) (k+1) 1
  let N := offShortDecoratedTrunkNumerator G T hw (Pi.single (loc p) 1) k e
  have hP : (C^k) (Pi.single (loc p) 1) e = h⁻¹^k*N :=
    (off_short_decorated_trunk_fixed_pivot G T hw h k e (loc p)).symm
  have hp : h⁻¹^k * h⁻¹^(1+a p+b p) = h⁻¹^(k+1+a p+b p) := by
    rw [←pow_add]
    congr 1
    omega
  have hA := off_short_clock_glue_signed h hh k (a p) (b p)
  change (-1:ℝ)^(k+1+a p+b p)*h^(k+1+a p+b p)*M = _ at hA
  have hCancel : h⁻¹^(k+1+a p+b p) * h^(k+1+a p+b p) = 1 := by
    rw [←mul_pow,inv_mul_cancel₀ hh.ne',one_pow]
  rw [hP]
  have hI : (∫ u in (0:ℝ)..S,
        (h⁻¹^k*N) * ((-1:ℝ)^k * offFreshDividedPower k (S-u)) *
        (w p*h⁻¹^(1+a p+b p)*(-1:ℝ)^(a p+b p)*
          ((a p+b p).choose (a p):ℝ)*offFreshDividedPower (a p+b p) u)) =
      (w p*N*h⁻¹^(k+1+a p+b p)*(-1:ℝ)^k*(-1:ℝ)^(a p+b p)*
        ((a p+b p).choose (a p):ℝ)) *
        ∫ u in (0:ℝ)..S, offFreshDividedPower k (S-u)*offFreshDividedPower (a p+b p) u := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    rw [←hp]
    ring
  rw [hI]
  calc
    _ = w p*N*(h⁻¹^(k+1+a p+b p)*
      ((-1:ℝ)^(k+1+a p+b p)*h^(k+1+a p+b p)*M)) := by
      change w p*N*(-1:ℝ)^(k+1+a p+b p)*M = _
      calc
        _ = w p*N*(1*((-1:ℝ)^(k+1+a p+b p)*M)) := by ring
        _ = w p*N*((h⁻¹^(k+1+a p+b p)*h^(k+1+a p+b p)) *
            ((-1:ℝ)^(k+1+a p+b p)*M)) := by rw [hCancel]
        _ = _ := by ring
    _ = _ := by
      rw [hA]
      dsimp only [S]
      ring

end
end JSP960.TrueFourCycle
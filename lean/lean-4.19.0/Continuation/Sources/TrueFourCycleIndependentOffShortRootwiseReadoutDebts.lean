module

public import TrueFourCycleIndependentOffShortActualRowsFromPortIdentity
public import TrueFourCycleIndependentOffShortFinitePortNegativeKernel
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset MeasureTheory intervalIntegral JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical BigOperators Interval
noncomputable section

/-- Concrete rootwise telescope. Three residuals separate the real
coefficient from its compatible leading term, the compatible term
from the relaxed finite port sum, and that finite sum from the full
negative kernel. The zero-trunk term is retained without subtraction. -/
theorem off_short_rootwise_readout_three_debts
    {P : Type*} (A : Finset P) (a b : P→ℕ) (w : P→ℝ)
    (G : Graph) (T : Finset Offer) (hw : ∀ τ∈T,Eligible G τ)
    (f : P→CutEdge G) (e : CutEdge G) (J : ℕ) (h : ℝ) (hh : 0<h)
    (root actual compatible infinite : ℝ) :
    let S := degreeGateNormHorizon h
    let C := physicalTransition G T hw h
    let relaxed := ∑ p∈A,∑ k∈range J,
      (w p*offShortDecoratedTrunkNumerator G T hw (Pi.single (f p) 1) k e) *
        (-1:ℝ)^(k+1+a p+b p)*degreeGateForkMass h (a p) (b p) (k+1) 1
    let finite := ∑ p∈A,∑ k∈range J, ∫ u in (0:ℝ)..S,
      ((C^k) (Pi.single (f p) 1) e) *
      ((-1:ℝ)^k*offFreshDividedPower k (S-u)) *
      (w p*h⁻¹^(1+a p+b p)*(-1:ℝ)^(a p+b p)*
        ((a p+b p).choose (a p):ℝ)*offFreshDividedPower (a p+b p) u)
    root+actual = root-infinite +
      ((actual-compatible)+(compatible-relaxed)+(infinite-finite)) := by
  intro S C relaxed finite
  have hEq : relaxed = -finite :=
    off_short_finite_port_negative_kernel A a b w G T hw f e J h hh
  rw [hEq]
  ring

/-- The two absolute positive debts and the factorial remainder are
charged separately; no cancellation within a rejected roster is used. -/
theorem off_short_rootwise_three_debts_abs
    (actual compatible relaxed infinite finite : ℝ) :
    |(actual-compatible)+(compatible-relaxed)+(infinite-finite)| ≤
      |actual-compatible|+|compatible-relaxed|+|infinite-finite| :=
  (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)

end
end JSP960.TrueFourCycle

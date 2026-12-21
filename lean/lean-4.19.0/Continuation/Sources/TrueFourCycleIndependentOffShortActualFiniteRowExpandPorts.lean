module

public import TrueFourCycleIndependentOffShortActualOrientedToPortsWeight
public import TrueFourCycleIndependentOffShortActualRowOperands
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory NormedSpace JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Interval
noncomputable section

/-- Literal expansion of the finite kernel into common-depth and
short-arm splits. The exact fork's binomial and factorial remain in
the matched local count (not in the earlier transport row). -/
theorem off_short_actual_finite_row_expand_ports
    (N d L J : ℕ) (G : Graph) (h : ℝ) (e : CutEdge G) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(mem_filter.mp h).2
    let S := degreeGateNormHorizon h
    offShortActualFiniteKernelRow N d L J G h e =
      ∫ u in (0:ℝ)..S,∑ k∈range J, ∑ f : CutEdge G, ∑ m∈range (2*L+1),
        ∑ a∈(range (L+1)).filter (fun a=>a≤ m ∧ m-a≤L),
        ((physicalTransition G T hw h)^k) (Pi.single f 1) e *
          ((-1:ℝ)^k*offFreshDividedPower k (S-u)) *
          (h⁻¹^(m+1)*(-1:ℝ)^m*(m.choose a:ℝ)*
            offFreshDividedPower m u*
            ((offShortCleanPortsAtPivot N d a (m-a) G f).card:ℝ)) := by
  intro T hw S
  unfold offShortActualFiniteKernelRow
  apply intervalIntegral.integral_congr
  intro u _
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [offShortActualLocalField,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  unfold offFreshDividedPower
  have hSign : (-u)^m = (-1:ℝ)^m*u^m := by rw [←mul_pow, neg_one_mul]
  rw [hSign]
  dsimp only [T,hw,S]
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

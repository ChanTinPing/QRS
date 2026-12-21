module

public import TrueFourCycleIndependentOffShortActualExponentialColumnTail
public import TrueFourCycleIndependentOffShortActualRowOperands
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset NormedSpace JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped BigOperators
noncomputable section

/-- Literal integrand bound for the difference of the two actual
kernel rows. All roots are summed before the local port width is
charged. This uses the actual infinite operator limit, not a finite
truncation of the exponential. -/
theorem off_short_actual_kernel_tail_integrand
    (N d L J : ℕ) (G : Graph) (h ζ u : ℝ)
    (hh : 1≤h) (hζ : 0≤ζ) (hu₀ : 0≤u) (huS : u≤degreeGateNormHorizon h)
    (hSmall : ζ*degreeGateNormHorizon h≤1)
    (hClock : 2*degreeGateNormHorizon h=Real.log (1+2*h))
    (hRow : let T := liveProposals (physicalCompleteOffers N) G
      let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
      ∀ e : CutEdge G, h⁻¹*(∑ τ : CutFace T,∑ j : CutEdge G,
        if e∈physicalFace G T hw τ ∧ j∈physicalFace G T hw τ ∧ j≠e
        then (1:ℝ) else 0) ≤ 2*(1+ζ)) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
    let S := degreeGateNormHorizon h
    let P := physicalTransition G T hw h
    let F (f : CutEdge G) := ∑ m∈range (2*L+1),(-u)^m*offShortActualLocalField N d L G h m f
    let D (e f : CutEdge G) := (exp ℝ ((-(S-u)) • P)) (Pi.single f 1) e -
      ∑ k∈range J, ((-(S-u))^k/(k.factorial:ℝ))*(P^k) (Pi.single f 1) e
    (∑ e : CutEdge G, |∑ f : CutEdge G,D e f*F f|) ≤
      ((2:ℝ)⁻¹^J*(9*Real.exp 4)*h^2)*
        (∑ m∈range (2*L+1),S^m*(∑ f : CutEdge G,|offShortActualLocalField N d L G h m f|)) := by
  intro T hw S P F D
  let C : ℝ := (2:ℝ)⁻¹^J*(9*Real.exp 4)*h^2
  have hC : 0≤C := by unfold C; positivity
  have hCol (f : CutEdge G) : (∑ e : CutEdge G, |D e f|)≤C :=
    off_short_actual_exponential_column_tail G T hw h S ζ u J f hh hζ hu₀ huS hSmall hClock hRow
  have hF (f : CutEdge G) : |F f|≤
      ∑ m∈range (2*L+1),S^m*|offShortActualLocalField N d L G h m f| := by
    unfold F
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun m _=>?_))
    rw [abs_mul,abs_pow,abs_neg,abs_of_nonneg hu₀]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu₀ huS _) (abs_nonneg _)
  calc
    _ ≤ ∑ e : CutEdge G,∑ f : CutEdge G,|D e f| * |F f| := by
      apply Finset.sum_le_sum
      intro e _
      simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun f=>D e f*F f) Finset.univ
    _ = ∑ f : CutEdge G,(∑ e : CutEdge G,|D e f|)*|F f| := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ ∑ f : CutEdge G,C*(∑ m∈range (2*L+1),S^m*|offShortActualLocalField N d L G h m f|) := by
      exact Finset.sum_le_sum fun f _=>mul_le_mul (hCol f) (hF f) (abs_nonneg _) hC
    _ = _ := by
      rw [←Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

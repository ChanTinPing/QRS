module

public import TrueFourCycleEffectiveCavityPhaseTail
public import TrueFourCycleEffectivePhysicalDyson
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix Set
open JSP960.BookJointSurvival JSP960.BookPrivateCavity JSP960.RemovalProcess JSP960.TerminalInvariants
noncomputable section
noncomputable local instance : DecidableEq Offer := Classical.decEq _

def effectivePhysicalRimRatio (g : Graph) (u : GraphVertex g)
    (θ : CutEdge g→ℝ→ℝ) (t : ℝ) (i j : effectivePhysicalSpoke g u) : ℝ :=
  let r := edge (offEndpoint u.1 i.1.1) (offEndpoint u.1 j.1.1)
  if hr : r∈g.toFinset then θ ⟨r,hr⟩ t else 1

def effectivePhysicalArrivalRatio (g : Graph) (u : GraphVertex g)
    (θ : CutEdge g→ℝ→ℝ) (t : ℝ) (_i j : effectivePhysicalSpoke g u) : ℝ := θ j.1 t

theorem effective_physical_rim_ratio_continuous (g : Graph) (u : GraphVertex g)
    (θ : CutEdge g→ℝ→ℝ) (hθ : ∀ e,Continuous (θ e)) (i j : effectivePhysicalSpoke g u) :
    Continuous (fun t=>effectivePhysicalRimRatio g u θ t i j) := by
  by_cases h : edge (offEndpoint u.1 i.1.1) (offEndpoint u.1 j.1.1)∈g.toFinset
  · simpa only [effectivePhysicalRimRatio,dite_eq_left h] using hθ ⟨_,h⟩
  · simp only [effectivePhysicalRimRatio,dite_eq_right h]
    exact continuous_const

theorem effective_physical_rim_ratio_close (g : Graph) (u : GraphVertex g)
    (θ : CutEdge g→ℝ→ℝ) {ε : ℝ} (hε : 0≤ε) (hθ : ∀ e t,|θ e t-1|≤ε)
    (t : ℝ) (i j : effectivePhysicalSpoke g u) :
    |effectivePhysicalRimRatio g u θ t i j-1|≤ε := by
  by_cases h : edge (offEndpoint u.1 i.1.1) (offEndpoint u.1 j.1.1)∈g.toFinset
  · simpa only [effectivePhysicalRimRatio,dite_eq_left h] using hθ ⟨_,h⟩ t
  · simp only [effectivePhysicalRimRatio,dite_eq_right h,sub_self,abs_zero]
    exact hε

theorem effective_physical_ratio_dyson
    {N Δ : ℕ} (g : Graph) (os : Finset Offer) (hw : ∀ a∈os, Eligible g a)
    (hpool : ∀ a, Eligible g a → a∈os) (hsorted : ∀ e∈g.toFinset,e.1<e.2)
    (hN : ∀ e∈g.toFinset,e.2<N)
    (hΔ : ∀ e∈g.toFinset,(edgeHitChoices os e).card≤Δ)
    (D : ℝ) (hD : 0<D) (u : GraphVertex g) [Nonempty (effectivePhysicalSpoke g u)]
    (θ : CutEdge g→ℝ→ℝ) (hθC : ∀ e,Continuous (θ e))
    {ε δ n γ a b : ℝ} (hε : 0≤ε) (hε₁ : ε≤1) (hδ : 0≤δ)
    (hθ : ∀ e t,|θ e t-1|≤ε)
    (hWheel : ‖localLinkDiscrepancy (physicalTransition g os hw D) (graphLeft g) (graphRight g) u‖
      + 3*ε*(Δ*D⁻¹) ≤ δ)
    (right : Bool) (hab : a≤b) {J : ℕ} (hJ : 1≤γ*(J:ℝ))
    (hn : 1≤n) (hnI : (Fintype.card (effectivePhysicalSpoke g u) : ℝ)≤n)
    (hPower : (b-a)*δ≤n^(-γ)) (hSmall : (b-a)*δ≤Real.log 2) :
    let W := fun t => effectiveMatrixCLM (I:=effectivePhysicalSpoke g u)
      (effectiveWeightedLink (effectivePhysicalLink g u D) (effectivePhysicalArrivalRatio g u θ t)
        (effectivePhysicalRimRatio g u θ t))
    let cap := (1+3*ε)*(Δ*D⁻¹)
    effectiveTwoMarginals (effectiveOrderedEvolution (A:=EffectiveEucEnd (effectivePhysicalSpoke g u))
      right a W b) (2*(J:ℝ)*(1+2*(b-a)*(cap+2))^J+2) := by
  exact effective_physical_dyson_marginals g os hw hpool hsorted hN hΔ D hD u
    (fun t=>effectivePhysicalArrivalRatio g u θ t) (fun t=>effectivePhysicalRimRatio g u θ t)
    (fun i j=>hθC j.1) (effective_physical_rim_ratio_continuous g u θ hθC)
    hε hε₁ hδ (fun t i j=>hθ j.1 t) (effective_physical_rim_ratio_close g u θ hε hθ)
    hWheel right hab hJ hn hnI hPower hSmall

#print axioms effective_physical_ratio_dyson
end
end JSP960.TrueFourCycle

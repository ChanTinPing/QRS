module

public import TrueFourCycleIndependentOffShortSoleAliasActualFixedStoppedWheel
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.TerminalDegreeAdaptive JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- Literal intersection guard supplies the stopped wheel corridor.
At accepted index j the mass is m₀-3j and the codegree normalizer is
N*(m/m₀)^2. Both are true accepted quantities. -/
theorem off_short_alias_actual_wheel_corridor
    (N : ℕ) (_hN : 12≤N) (hEnd : 1≤lowerCommonM₀ N-3*(lowerCommonSteps N:ℝ)) :
    ∀ j G,offShortReleaseGood N j G→G.Nodup ∧
      (G.toFinset.card:ℝ)=lowerCommonM₀ N-3*(j:ℝ) ∧ G.toFinset.Nonempty ∧
      (∀ e∈G,e.1<e.2) ∧ (∀ e∈G,
       (1-(N:ℝ)^(-offDeepA))*(((N:ℝ)/(lowerCommonM₀ N)^2)*(lowerCommonM₀ N-3*(j:ℝ))^2)≤
        ((trackingWedges (physicalCompleteOffers N) G e).card:ℝ) ∧
       ((trackingWedges (physicalCompleteOffers N) G e).card:ℝ)≤
        (1+(N:ℝ)^(-offDeepA))*(((N:ℝ)/(lowerCommonM₀ N)^2)*(lowerCommonM₀ N-3*(j:ℝ))^2)) := by
  intro j G hg
  have hA := hg.1.1.1
  have hs : CompleteAcceptedAt N j G := hA.2.1
  have hMass := (physicalCompleteStateOK_realMass hs).symm
  have hCut : j≤lowerCommonSteps N := by
    have hCut := hA.1
    norm_num [lowerCommonSteps,sharedCutEta,offDeepEta] at hCut ⊢
    exact hCut
  have hj : (j:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hCut
  have hm : 0<lowerCommonM₀ N-3*(j:ℝ) := by linarith only [hEnd,hj]
  have hm₀ : 0<lowerCommonM₀ N := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  refine ⟨hs.1,hMass,?_,(fun e he=>(physicalCompleteGraph_labels N (hg.2.2.subset he)).1),?_⟩
  · have hC : (0:ℝ)<G.toFinset.card := hMass.symm ▸ hm
    exact Finset.card_pos.mp (by exact_mod_cast hC)
  · intro e he
    have hRow := hA.2.2 e (List.mem_toFinset.mpr he)
    have hEq : edgeHitChoices (liveProposals (physicalCompleteOffers N) G) e =
        trackingWedges (physicalCompleteOffers N) G e := by
      ext τ
      simp [edgeHitChoices,liveProposals,trackingWedges,mem_offerEdges,and_assoc]
    rw [hEq] at hRow
    have hNorm : wheelCutDensity N (lowerCommonM₀ N) j=
      ((N:ℝ)/(lowerCommonM₀ N)^2)*(lowerCommonM₀ N-3*(j:ℝ))^2 := by
      unfold wheelCutDensity wheelCutMass
      field_simp [hm₀.ne']
    rw [hNorm] at hRow
    obtain ⟨hL,hR⟩ := abs_le.mp hRow
    constructor <;> nlinarith only [hL,hR]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

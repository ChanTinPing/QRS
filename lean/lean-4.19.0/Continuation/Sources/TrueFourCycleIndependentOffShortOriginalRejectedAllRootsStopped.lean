module

public import TrueFourCycleIndependentOffShortOwnActualRejectionEmbedding
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Weighted population rejection cost after grouping *all* original
roots into their local ports. No extra root factor is present. -/
theorem off_short_original_rejected_all_roots_stopped
    (N i d M J a b : ℕ) (good : ℕ→Graph→Prop)
    (hWheel : ∀ G,good i G → offDeepWheelGood N i G)
    (h q U : ℝ) (hEq : h=wheelCutDensity N (lowerCommonM₀ N) i) (hq : 0≤q)
    (A : ∀ G, (p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G) → (k : ℕ) →
      let T := liveProposals (physicalCompleteOffers N) G
      let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(mem_filter.mp h).2
      Finset (Σ e : CutEdge G, {D : List (OffNativeTrunkStep G T) //
        D.length=k ∧ offNativeTrunkChain hw (offShortActualLocalPivot N d a b G p) D e}))
    (hBad : ∀ G,good i G→∀ p k,∀ D∈A G p k,
      ∃ j<k,offFreshActualBadLabelAt (offShortActualLocalStart N d a b G p)
        (D.2.val.map OffNativeTrunkStep.move) j)
    (hCap : ∀ G,good i G→∀ p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G,
      (offShortActualLocalStart N d a b G p).2.card+J≤M)
    (hh : 1≤h) (hδ : (N:ℝ)^(-offDeepA)≤1)
    (hSmall : 2*(N:ℝ)^(-offDeepA)*degreeGateNormHorizon h≤1)
    (hClock : 2*degreeGateNormHorizon h=Real.log (1+2*h))
    (hWidth : guardedHostMean (physicalCompleteOffers N) good
      (fun G=>h⁻¹^(1+a+b)*((degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).card:ℝ))
      i 0 (physicalCompleteGraph N)≤U) :
    guardedHostMean (physicalCompleteOffers N) good (fun G=>
      ∑ p∈(degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).attach,
        q*(∑ k∈range (J+1),((A G p k).card:ℝ)*degreeGateForkMass h a b (k+1) 1))
      i 0 (physicalCompleteGraph N) ≤
        (q*((a+b).choose a:ℝ)*(degreeGateNormHorizon h)^(1+a+b)*
          ((12*Real.exp 1)*(M:ℝ)*degreeGateNormHorizon h))*U := by
  refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N) good _
    (fun G=>∑ p∈(degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).attach,
        q*(∑ k∈range (J+1),((offShortActualLocalRejectedWords N d a b G p k).card:ℝ)*
          degreeGateForkMass h a b (k+1) 1))
    0 i (physicalCompleteGraph N) (fun G hg=>?_)).trans
    (off_short_own_actual_stopped_rejection N i d M J a b good hWheel h q U hEq hq hCap
      hh hδ hSmall hClock hWidth)
  have hg' : good i G := by simpa using hg
  apply Finset.sum_le_sum
  intro p _
  apply mul_le_mul_of_nonneg_left _ hq
  apply Finset.sum_le_sum
  intro k _
  have hCount := off_short_original_rejected_all_roots_at_port_count N d a b k G p
    (A G p k) (hBad G hg' p k)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCount)
    (degree_gate_fork_mass_pos h (by linarith) a b (k+1))

end
end JSP960.TrueFourCycle
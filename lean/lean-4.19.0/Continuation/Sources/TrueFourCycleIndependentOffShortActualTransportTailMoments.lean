module

public import TrueFourCycleIndependentOffShortActualUnifiedPortWidth
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Simultaneously bound the transported width and the actual third
debt by the same local moment on the same accepted-prefix law. -/
theorem off_short_release_actual_transport_and_tail
    (N i d B L J : ℕ) (base : Offer) (dial h ζ v : ℝ)
    (hEq : h=wheelCutDensity N (lowerCommonM₀ N) i)
    (hh : 1≤h) (hζ : 0≤ζ) (hSmall : ζ*degreeGateNormHorizon h≤1)
    (hClock : 2*degreeGateNormHorizon h=Real.log (1+2*h))
    (hq : 0≤degreeGateModelQ h 1)
    (good : ℕ→Graph→Prop)
    (hSort : ∀ G,good i G→∀ e : CutEdge G,e.val.1≤e.val.2)
    (hRow : ∀ G,good i G→let T := liveProposals (physicalCompleteOffers N) G
      let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
      ∀ e : CutEdge G, h⁻¹*(∑ τ : CutFace T,∑ j : CutEdge G,
        if e∈physicalFace G T hw τ ∧ j∈physicalFace G T hw τ ∧ j≠e
        then (1:ℝ) else 0) ≤ 2*(1+ζ))
    (hWidth : ∀ a≤L,∀ b≤L,
      guardedHostMean (physicalCompleteOffers N) good
        (fun G=>h⁻¹^(a+1+b)*((degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).card:ℝ))
        i 0 (physicalCompleteGraph N)≤offShortReleaseLocalWidth a b*((N:ℝ)*h)) :
    guardedHostMean (physicalCompleteOffers N) good
      (offShortActualTransportWidth N d L v h) i 0 (physicalCompleteGraph N)≤
        (N:ℝ)^v*offShortReleasePortWidth N L h ∧
    guardedHostMean (physicalCompleteOffers N) good
      (offShortActualHostDebt N i d B L J base dial 2) i 0 (physicalCompleteGraph N)≤
        (degreeGateModelQ h 1*offShortReleasePortWidth N L h)*
          ((9*Real.exp 4)*(2:ℝ)⁻¹^(J+1)*h^2) := by
  let S := degreeGateNormHorizon h
  let R (G : Graph) := S*(∑ m∈range (2*L+1), S^m*
    (∑ f : CutEdge G,|offShortActualLocalField N d L G h m f|))
  let T := ((9*Real.exp 4)*(2:ℝ)⁻¹^(J+1)*h^2)
  let q := degreeGateModelQ h 1
  have hU := off_short_release_guarded_port_width N i d L h (by linarith) good hWidth
  constructor
  · have hId : offShortActualTransportWidth N d L v h = (fun G=>(N:ℝ)^v*R G) := by
      funext G
      unfold offShortActualTransportWidth R
      ring
    rw [hId,guardedHostMean_mul]
    exact mul_le_mul_of_nonneg_left hU (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N) good _
      (fun G=> (q*T)*R G) 0 i (physicalCompleteGraph N) (fun G hg=>?_)).trans ?_
    · have hg' : good i G := by simpa using hg
      have hTail := off_short_actual_root_tail_sum N d L J G h ζ hh hζ hSmall hClock hq (hRow G hg')
      refine le_trans ?_ (hTail.trans_eq ?_)
      · simp only [offShortActualHostDebt,←hEq,dite_eq_left (hSort G hg'),
          show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,ite_false,le_refl]
      · unfold q T R S; ring
    · rw [guardedHostMean_mul]
      exact (mul_le_mul_of_nonneg_left hU (mul_nonneg hq (by unfold T; positivity))).trans_eq (by
        unfold T; ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

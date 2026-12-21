module

public import TrueFourCycleIndependentOffShortActualStoppedRejectedPorts
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- First true paired relative debt with the actual port count.
Taking one physical column per available port is essential here. -/
theorem off_short_actual_stopped_calibrated_ports
    (N i d J a b : ℕ) (good : ℕ→Graph→Prop)
    (h q η U ζ : ℝ) (hq : 0≤q) (hη : 0≤η)
    (P : Graph→Finset DegreeGateHostMarkedObject)
    (f : ∀ G, (P G)→CutEdge G)
    (hPort : ∀ G,good i G→P G⊆degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G)
    (hh : 1≤h) (hζ : 0≤ζ) (hSmall : ζ*degreeGateNormHorizon h≤1)
    (hClock : 2*degreeGateNormHorizon h=Real.log (1+2*h))
    (hRow : ∀ G,good i G→
      let T := liveProposals (physicalCompleteOffers N) G
      let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(mem_filter.mp h).2
      ∀ e : CutEdge G, h⁻¹*(∑ τ : CutFace T,∑ j : CutEdge G,
        if e∈physicalFace G T hw τ ∧ j∈physicalFace G T hw τ ∧ j≠e
        then (1:ℝ) else 0) ≤ 2*(1+ζ))
    (hPow : ∀ G,good i G→
      let T := liveProposals (physicalCompleteOffers N) G
      let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(mem_filter.mp h).2
      ∀ k : ℕ,∀ e j : CutEdge G,0≤((offShortTrueIncidenceMatrix G T hw h)^k) e j)
    (hWidth : guardedHostMean (physicalCompleteOffers N) good
      (fun G=>h⁻¹^(1+a+b)*((degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).card:ℝ))
      i 0 (physicalCompleteGraph N)≤U) :
    guardedHostMean (physicalCompleteOffers N) good (fun G=>
      let T := liveProposals (physicalCompleteOffers N) G
      let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(mem_filter.mp h).2
      ∑ p∈(P G).attach, q*η*(∑ k∈range J,
        (h^k*degreeGateForkMass h a b (k+1) 1)*
        (∑ e : CutEdge G,((offShortTrueIncidenceMatrix G T hw h)^k) e (f G p))))
      i 0 (physicalCompleteGraph N) ≤
        (q*((a+b).choose a:ℝ)*(degreeGateNormHorizon h)^(1+a+b)*
          ((3*Real.exp 2)*h*η))*U := by
  let S := degreeGateNormHorizon h
  let C := q*((a+b).choose a:ℝ)*S^(1+a+b)*((3*Real.exp 2)*h*η)
  have hS : 0≤S := (degree_gate_normal_horizon_pos h (by linarith)).le
  have hC : 0≤C := by dsimp [C]; positivity
  refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N) good _
    (fun G=>C*(h⁻¹^(1+a+b)*((degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).card:ℝ)))
    0 i (physicalCompleteGraph N) (fun G hg=>?_)).trans ?_
  · have hg' : good i G := by simpa using hg
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(mem_filter.mp h).2
    dsimp only
    calc
      _ ≤ ∑ _p∈(P G).attach,C*h⁻¹^(1+a+b) := by
        apply Finset.sum_le_sum
        intro p _
        have hd := off_short_true_port_signed_mass_cap_unsigned G T hw h ζ a b J (f G p)
          hh hζ hSmall hClock (hRow G hg') (fun k e=>hPow G hg' k e (f G p))
        refine (mul_le_mul_of_nonneg_left hd (mul_nonneg hq hη)).trans_eq ?_
        dsimp only [C]
        change q*η*((((a+b).choose a:ℝ)*h⁻¹^(1+a+b)*S^(1+a+b))*((3*Real.exp 2)*h))=_
        ring
      _ = C*(h⁻¹^(1+a+b)*((P G).card:ℝ)) := by simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card (hPort G hg')) (by positivity)) hC
  · rw [guardedHostMean_mul]
    exact mul_le_mul_of_nonneg_left hWidth hC

end
end JSP960.TrueFourCycle

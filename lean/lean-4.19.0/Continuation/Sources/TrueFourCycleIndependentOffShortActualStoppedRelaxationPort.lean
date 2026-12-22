module

public import TrueFourCycleIndependentOffShortActualRejectedPortFullPrice
public import TrueFourCycleIndependentOffShortOwnActualStoppedRejection
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalDegreeAdaptive
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def offShortActualStopRelaxationPortCost
    (N d B J a b : ℕ) (G : Graph) (h : ℝ) : ℝ :=
  let T := liveProposals (physicalCompleteOffers N) G
  ∑ e : CutEdge G, ∑ p∈(degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).attach.filter
    (fun p=>p.val∈offShortCleanLocalPorts N d a b G),
    let A := offShortActualPortWordsAtRoot N d a b J G e p
    let s := offShortActualLocalStart N d a b G p
    let m (W : List (OffFreshBackwardMove G T)) :=
      degreeGateModelQ h 1*degreeGateForkMass h a b (W.length+1) 1
    ((∑ W∈A.filter (fun W=>W.length<B),m W)+
     (∑ W∈A.filter (fun W=>B≤W.length ∧ J<W.length+1+a+b),m W))+
     (∑ W∈A.filter (fun W=>B≤W.length ∧ W.length+1+a+b≤J ∧
       ¬∀ j,¬offFreshActualBadLabelAt s W j),m W)

set_option maxHeartbeats 1200000 in
/-- All three actual sublist costs on one stopped prefix, with the
native normalized port count and the existing stopped rejection law.
Only the head/upper/old fees appear, not the exponential tail. -/
theorem off_short_actual_stopped_rejected_port_full_price
    (N i d B L J a b M : ℕ) (ha : a≤L) (hb : b≤L)
    (good : ℕ→Graph→Prop) (hWheel : ∀ G,good i G → offDeepWheelGood N i G)
    (h ζ U : ℝ) (hEq : h=wheelCutDensity N (lowerCommonM₀ N) i)
    (hh : 1≤h) (hζ : 0≤ζ) (hSmall : ζ*degreeGateNormHorizon h≤1)
    (hClock : 2*degreeGateNormHorizon h=Real.log (1+2*h))
    (hq : 0≤degreeGateModelQ h 1)
    (hδ : (N:ℝ)^(-offDeepA)≤1)
    (hSmall' : 2*(N:ℝ)^(-offDeepA)*degreeGateNormHorizon h≤1)
    (hCap : ∀ G,good i G→∀ p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G,
      (offShortActualLocalStart N d a b G p).2.card+J≤M)
    (hRow : ∀ G,good i G→let T := liveProposals (physicalCompleteOffers N) G
      let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
      ∀ e : CutEdge G, h⁻¹*(∑ τ : CutFace T,∑ j : CutEdge G,
        if e∈physicalFace G T hw τ ∧ j∈physicalFace G T hw τ ∧ j≠e
        then (1:ℝ) else 0) ≤ 2*(1+ζ))
    (hWidth : guardedHostMean (physicalCompleteOffers N) good
      (fun G=>h⁻¹^(1+a+b)*((degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).card:ℝ))
      i 0 (physicalCompleteGraph N)≤U) :
    let S := degreeGateNormHorizon h
    let x := S*(2*(1+ζ))
    guardedHostMean (physicalCompleteOffers N) good
      (fun G=>offShortActualStopRelaxationPortCost N d B J a b G h) i 0 (physicalCompleteGraph N) ≤
    (degreeGateModelQ h 1*((a+b).choose a:ℝ)*S^(1+a+b))*U*
      ((B:ℝ)*(max 1 x)^B+(2:ℝ)⁻¹^(J-2*L)*(9*Real.exp 4)*h^2+
        (12*Real.exp 1)*(M:ℝ)*S) := by
  intro S x
  let q := degreeGateModelQ h 1
  let c := q*((a+b).choose a:ℝ)*S^(1+a+b)
  let D := (B:ℝ)*(max 1 x)^B+(2:ℝ)⁻¹^(J-2*L)*(9*Real.exp 4)*h^2
  let P (G : Graph) := degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G
  let F (G : Graph) := ∑ p∈(P G).attach,
      q*(∑ k∈range (J+1),((offShortActualLocalRejectedWords N d a b G p k).card:ℝ)*
        degreeGateForkMass h a b (k+1) 1)
  let W (G : Graph) := h⁻¹^(1+a+b)*((P G).card:ℝ)
  have hS : 0≤S := (degree_gate_normal_horizon_pos h (by linarith)).le
  have hcD : 0≤c*D := by unfold c D q; positivity
  refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N) good _
    (fun G=> (c*D)*W G+F G) 0 i (physicalCompleteGraph N) (fun G hg=>?_)).trans ?_
  · have hg' : good i G := by simpa using hg
    unfold offShortActualStopRelaxationPortCost
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ p∈(P G).attach.filter (fun p=>p.val∈offShortCleanLocalPorts N d a b G),
          ((c*h⁻¹^(1+a+b))*D+
            q*(∑ k∈range (J+1),((offShortActualLocalRejectedWords N d a b G p k).card:ℝ)*
              degreeGateForkMass h a b (k+1) 1)) :=
        Finset.sum_le_sum fun p _=>off_short_actual_rejected_port_full_price N d B L J a b G p
          ha hb h ζ hh hζ hSmall hClock hq (hRow G hg')
      _ ≤ ∑ p∈(P G).attach, ((c*h⁻¹^(1+a+b))*D+
            q*(∑ k∈range (J+1),((offShortActualLocalRejectedWords N d a b G p k).card:ℝ)*
              degreeGateForkMass h a b (k+1) 1)) := by
        have hSub : ((P G).attach.filter (fun p=>p.val∈offShortCleanLocalPorts N d a b G)) ⊆
            (P G).attach := Finset.filter_subset _ _
        refine Finset.sum_le_sum_of_subset_of_nonneg hSub ?_
        intro p _ _
        have hf (k : ℕ) := degree_gate_fork_mass_pos h (by linarith) a b (k+1)
        refine add_nonneg ?_ (mul_nonneg hq (Finset.sum_nonneg (fun k _=>mul_nonneg (Nat.cast_nonneg _) (hf k))))
        have hc : 0≤c := by unfold c q; positivity
        have hD : 0≤D := by unfold D; positivity
        exact mul_nonneg (mul_nonneg hc (by positivity)) hD
      _ = _ := by unfold W F; simp only [Finset.sum_add_distrib,Finset.sum_const,
          Finset.card_attach,nsmul_eq_mul]; ring
  · rw [degree_gate_guarded_mean_add,guardedHostMean_mul]
    have hPaid := off_short_own_actual_stopped_rejection N i d M J a b good hWheel
      h q U hEq hq hCap hh hδ hSmall' hClock hWidth
    exact (add_le_add (mul_le_mul_of_nonneg_left hWidth hcD) hPaid).trans_eq (by
      unfold c D q S; ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

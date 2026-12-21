module

public import TrueFourCycleLongInjectiveActualShapeRoster
public import TrueFourCycleLongInjectiveActualCellPhase
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal
noncomputable section

/-- Sum clock error only once per genuine ordered atom. The mark
coordinate proves disjointness of the type fibres, so this costs the
actual total physical count, not number-of-types times a uniform cap. -/
theorem longInjective_actual_all_type_clock_count_fold
    (N d k B L J a b : ℕ) (G : Graph) (base : Offer) (e : CutEdge G)
    (hS : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (h Deg η ε : ℝ) (hh : 0<h) (hDeg : 0<Deg) (hη : 0≤η) (hε : 0≤ε)
    (f : DegreeGateHostMarkedObject→ℝ)
    (hClock : ∀ τ∈liveProposals (physicalCompleteOffers N) G,
      let A := longInjectiveOrderedCell N d k B L J a b G base τ e hS
      |(∑ z∈A,f z)-(∑ z∈A,offShortActualNativeLeadingWeight h k z)|≤
        (A.card:ℝ)*(η*(degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1)))
    (hGeom : let S := longInjectiveActualAllTypeShape N d k B L J a b G base e hS
      |(S.card:ℝ)-longInjectivePhaseCountPrediction h Deg k a b|≤
        ε*longInjectivePhaseCountPrediction h Deg k a b) :
    let S := longInjectiveActualAllTypeShape N d k B L J a b G base e hS
    let α := (6*h/Deg)*degreeGateModelQ h 1
    let M := longInjectiveSignedPhaseAtom (degreeGateNormHorizon h) k a b
    |(∑ z∈S,f z)-α*M|≤(η*(1+ε)+ε)*|α*M| := by
  classical
  intro S α M
  let T := liveProposals (physicalCompleteOffers N) G
  let A (τ : Offer) := longInjectiveOrderedCell N d k B L J a b G base τ e hS
  let w := longInjectiveLeadingCoeff h k a b
  have hDis : (T : Set Offer).PairwiseDisjoint A := by
    intro τ hτ σ hσ hne
    change Disjoint (A τ) (A σ)
    apply Finset.disjoint_left.mpr
    intro z hz hv
    apply hne
    exact (longInjective_actual_shape_type_read N d k B L J a b G base τ e hS he z hz).symm.trans
      (longInjective_actual_shape_type_read N d k B L J a b G base σ e hS he z hv)
  have hAbs : degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1≤|w| := by
    unfold w longInjectiveLeadingCoeff
    rw [show (-1:ℝ)^(k+1+a+b)*degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1 =
      (-1:ℝ)^(k+1+a+b)*(degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1) by ring,
      abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact le_abs_self _
  have hOne (τ : Offer) (ht : τ∈T) :
      |(∑ z∈A τ,f z)-(A τ).card*w|≤(A τ).card*η*|w| := by
    have hSum : (∑ z∈A τ,offShortActualNativeLeadingWeight h k z)=(A τ).card*w := by
      calc
        _ = ∑ z∈A τ,w := sum_congr rfl (fun z hz =>
          longInjective_actual_ordered_leading_constant N d k B L J a b G base τ e hS h z hz)
        _ = _ := by simp [nsmul_eq_mul]
    have H := hClock τ ht
    change |(∑ z∈A τ,f z)-(∑ z∈A τ,offShortActualNativeLeadingWeight h k z)|≤_ at H
    rw [hSum] at H
    exact H.trans (by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_left hAbs (by positivity))
  have hFold : |(∑ z∈S,f z)-S.card*w|≤S.card*η*|w| := by
    have hF : (∑ z∈S,f z)=∑ τ∈T,∑ z∈A τ,f z := Finset.sum_biUnion hDis
    have hC : (S.card:ℝ)=∑ τ∈T,((A τ).card:ℝ) := by
      exact_mod_cast Finset.card_biUnion hDis
    rw [hF,hC,Finset.sum_mul,←Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul,Finset.sum_mul]
    exact sum_le_sum hOne
  exact longInjective_actual_cell_phase_error h Deg hh hDeg k a b S.card (∑ z∈S,f z)
    ε η (by positivity) hε hη hGeom (by rw [mul_comm η]; exact hFold)
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

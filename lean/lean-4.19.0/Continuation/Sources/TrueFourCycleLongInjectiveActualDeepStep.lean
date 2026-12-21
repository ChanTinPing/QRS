module

public import TrueFourCycleLongInjectiveActualSelectedDeep
public import TrueFourCycleLongInjectiveAcceptedMiddleTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter MeasureTheory Set JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators ENNReal Interval
noncomputable section

def longInjectiveActualDeepScore
    (n d q : ℕ) (G : Graph) (Select : DegreeGateHostMarkedObject→Prop)
    (grad : Edge→ℝ) (b : ℝ) : ℝ :=
  let T := liveProposals (physicalCompleteOffers n) G
  (∑ e∈(physicalCompleteGraph n).toFinset.filter (fun e=>e∈G),
    grad e*(∑ τ∈T,longInjectivePhysicalSelectedDeep n d q G e τ Select b))/(T.card:ℝ)

theorem longInjective_selected_deep_continuous
    (n d q : ℕ) (G : Graph) (e : Edge) (τ : Offer) (Select : DegreeGateHostMarkedObject→Prop) :
    Continuous (longInjectivePhysicalSelectedDeep n d q G e τ Select) := by
  unfold longInjectivePhysicalSelectedDeep
  let L := degreeGatePhysicalRootMarks n d G e τ
  refine continuous_const.mul ?_
  generalize hL : degreeGatePhysicalRootMarks n d G e τ = W
  clear hL L
  induction W with
  | nil => exact continuous_const
  | cons z W ih =>
    have hCont : Continuous (fun a : ℝ =>
        let w : DegreeGateHostMarkedObject := (e,(z.1.1.1,z.2.1.1.1),τ)
        if (decide (DegreeGateDeepMark d q w)) && decide (Select w) then
          degreeGateNativeMarkedCoefficient n d G 1 a w else 0) := by
      dsimp only
      split
      · exact longInjective_native_mark_dial_continuous n d G 1 _
      · exact continuous_const
    exact hCont.add ih

theorem longInjective_actual_deep_continuous
    (n d q : ℕ) (G : Graph) (Select : DegreeGateHostMarkedObject→Prop) (grad : Edge→ℝ) :
    Continuous (longInjectiveActualDeepScore n d q G Select grad) := by
  unfold longInjectiveActualDeepScore
  refine (continuous_finset_sum _ fun e _=>continuous_const.mul
    (continuous_finset_sum _ fun τ _=>longInjective_selected_deep_continuous n d q G e τ Select)).div_const _

/-- The true live triangle count cancels the number of actual terminal
types when each selected per-type deep atom sum is paid by ε. -/
theorem longInjective_actual_deep_score_cap
    (n d q : ℕ) (G : Graph) (Select : DegreeGateHostMarkedObject→Prop) (grad : Edge→ℝ)
    (b ε : ℝ) (hε : 0≤ε) :
    let T := liveProposals (physicalCompleteOffers n) G
    T.Nonempty →
    (∀ e∈G,|grad e|≤(n:ℝ)) →
    (∀ e∈G,∀ τ∈T,|longInjectivePhysicalSelectedDeep n d q G e τ Select b|≤ε) →
    |longInjectiveActualDeepScore n d q G Select grad b|≤(n:ℝ)^3*ε := by
  intro T hT hGrad hPoint
  let E := (physicalCompleteGraph n).toFinset.filter (fun e=>e∈G)
  let x := (n:ℝ)
  have hTC : (0:ℝ)<T.card := by exact_mod_cast hT.card_pos
  have hE : (E.card:ℝ)≤x^2 := by
    unfold x
    exact_mod_cast (show E.card≤n^2 from
      (Finset.card_filter_le _ _).trans (by
        simpa [physicalCompleteGraph,physicalCompleteEdges_card] using Nat.choose_le_pow n 2))
  unfold longInjectiveActualDeepScore
  change |(∑ e∈E,grad e*(∑ τ∈T,longInjectivePhysicalSelectedDeep n d q G e τ Select b))/
    (T.card:ℝ)|≤_
  rw [abs_div,abs_of_pos hTC]
  apply (div_le_iff₀ hTC).2
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _e∈E,x*((T.card:ℝ)*ε) := by
      refine sum_le_sum fun e he=>?_
      have hG := (mem_filter.mp he).2
      rw [abs_mul]
      refine mul_le_mul (hGrad e hG) ?_ (abs_nonneg _) (by positivity)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact (sum_le_sum fun τ hτ=>hPoint e hG τ hτ).trans_eq (by simp)
    _ = (E.card:ℝ)*(x*((T.card:ℝ)*ε)) := by simp
    _ ≤ x^2*(x*((T.card:ℝ)*ε)) := mul_le_mul_of_nonneg_right hE (by positivity)
    _ = _ := by ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

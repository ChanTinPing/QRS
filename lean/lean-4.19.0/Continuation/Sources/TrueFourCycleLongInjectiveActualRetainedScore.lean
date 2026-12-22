module

public import TrueFourCycleLongInjectiveAcceptedRetained
public import TerminalEdgeMassNativePrefixWeightedLinearize
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem longInjective_live_three_incidence (N : ℕ) (G : Graph) :
    let T := liveProposals (physicalCompleteOffers N) G
    (∑ e∈G.toFinset,(edgeHitChoices T e).card : ℝ)=3*(T.card:ℝ) := by
  intro T
  have H := degree_gate_face_incidence_exchange G T (fun _ ht=>(mem_filter.mp ht).2)
    (fun _=>(1:ℝ))
  simp only [degreeGateIncDegree,mul_one] at H
  have HH (t : Offer) : (∑ _e∈t.edges.toFinset,(1:ℝ))=3 := by
    change (∑ _e∈faceEdges t,(1:ℝ))=3
    rw [Finset.sum_const,nsmul_eq_mul,faceEdges_card]
    norm_num
  simp_rw [HH] at H
  simpa [edgeHitChoices,Finset.sum_const,nsmul_eq_mul,mul_comm] using H.symm

theorem longInjective_actual_live_denominator
    (N : ℕ) (hn : 12≤N) (z : TrackingState) (hi : z.index≤sharedBFLH N)
    (hz : physicalCompleteStateOK N z) (hStripe : longInjectiveStripe N z)
    (hδ : longInjectiveDelta N z.index≤1/2) :
    let T := liveProposals (physicalCompleteOffers N) z.graph
    let h := sharedBFLD N z.index
    0<(T.card:ℝ) ∧ h*(z.graph.toFinset.card:ℝ)≤6*(T.card:ℝ) := by
  intro T h
  have hh : 0<h := by
    have hp := longInjective_density_pos hn hi
    have hn₀ : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    dsimp [h,sharedBFLD]
    positivity
  have H := longInjective_actual_live_row hn z hi hz hStripe
  have hEach (e : Edge) (he : e∈z.graph.toFinset) : h/2≤((edgeHitChoices T e).card:ℝ) := by
    have h0 := H.2.2.2.2 e (List.mem_toFinset.mp he)
    rw [←incidence_live_eq_tracking,incidence_eq_edgeHitChoices] at h0
    have hA := (abs_le.mp h0).1
    have hB := mul_le_mul_of_nonneg_right hδ hh.le
    nlinarith only [hA,hB]
  have hSum := sum_le_sum (fun e he=>hEach e he)
  rw [longInjective_live_three_incidence N z.graph] at hSum
  simp only [Finset.sum_const,nsmul_eq_mul] at hSum
  have hCard : (0:ℝ)<z.graph.toFinset.card := by exact_mod_cast H.2.2.1.card_pos
  refine ⟨?_,by nlinarith only [hSum]⟩
  have hPos := mul_pos hCard (show 0<h/2 by positivity)
  linarith only [hPos,hSum]

/-- Fold all true root weights of a one-orientation selection. The
factor 2 belongs to the native score, and not to the per-root count
of six ordered child/anchor roles. -/
theorem longInjective_actual_retained_score_from_roots
    (N d : ℕ) (z : TrackingState) (hn : 12≤N) (hi : z.index≤sharedBFLH N)
    (hz : physicalCompleteStateOK N z) (hStripe : longInjectiveStripe N z)
    (hδ : longInjectiveDelta N z.index≤1/2)
    (A : Finset DegreeGateHostMarkedObject) (hA : ∀ w∈A,w.1∈z.graph)
    (grad : Edge→ℝ) (b B C : ℝ) (hB : 0≤B) (hC : 0≤C)
    (hG : ∀ e∈z.graph,|grad e|≤B)
    (hRoot : ∀ e∈z.graph,
      |∑ w∈A.filter (fun w=>w.1=e),degreeGateNativeMarkedCoefficient N d z.graph 1 b w|≤C) :
    |offNativeRetainedDialScore N d z.graph A grad b|≤
      12*B*C/sharedBFLD N z.index := by
  let T := liveProposals (physicalCompleteOffers N) z.graph
  let h := sharedBFLD N z.index
  let G := z.graph.toFinset
  have hh : 0<h := by
    have hp := longInjective_density_pos hn hi
    have hn₀ : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    dsimp [h,sharedBFLD]
    positivity
  obtain ⟨hT,hRel⟩ := longInjective_actual_live_denominator N hn z hi hz hStripe hδ
  let c (w : DegreeGateHostMarkedObject) := degreeGateNativeMarkedCoefficient N d z.graph 1 b w
  have hf : (∑ w∈A,grad w.1*c w)=∑ e∈G,grad e*(∑ w∈A.filter (fun w=>w.1=e),c w) := by
    rw [←sum_fiberwise_of_maps_to (s:=A) (t:=G) (g:=fun w=>w.1)
      (show ∀ w∈A,w.1∈G from fun w hw=>List.mem_toFinset.mpr (hA w hw))]
    refine sum_congr rfl (fun e _=>?_ )
    rw [Finset.mul_sum]
    refine sum_congr rfl (fun w hw=>?_ )
    rw [(mem_filter.mp hw).2]
  have hSum : |∑ e∈G,grad e*(∑ w∈A.filter (fun w=>w.1=e),c w)|≤
      (G.card:ℝ)*(B*C) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [show (G.card:ℝ)*(B*C)=∑ _e∈G,B*C by simp [Finset.sum_const,nsmul_eq_mul]]
    refine sum_le_sum (fun e he=>?_ )
    rw [abs_mul]
    exact mul_le_mul (hG e (List.mem_toFinset.mp he)) (hRoot e (List.mem_toFinset.mp he))
      (abs_nonneg _) hB
  unfold offNativeRetainedDialScore
  rw [hf,abs_div,abs_mul,abs_of_pos hT,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  apply (div_le_iff₀ hT).mpr
  have hAux := mul_le_mul_of_nonneg_left hSum (by norm_num : (0:ℝ)≤2)
  have H := mul_le_mul_of_nonneg_left hRel (show 0≤2*B*C by positivity)
  apply hAux.trans
  have H' : 2*((G.card:ℝ)*(B*C))≤(12*B*C*(T.card:ℝ))/h := by
    apply (le_div_iff₀ hh).mpr
    nlinarith only [H]
  exact H'.trans_eq (div_mul_eq_mul_div _ _ _).symm

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

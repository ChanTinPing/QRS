module

public import TrueFourCycleIndependentOffThickActualGradientScale
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

theorem off_thick_actual_live_incidence_mass (N : ℕ) (G : Graph) :
    (∑ e∈G.toFinset,((edgeHitChoices (liveProposals (physicalCompleteOffers N) G) e).card:ℝ)) =
      3*((liveProposals (physicalCompleteOffers N) G).card:ℝ) := by
  let T := liveProposals (physicalCompleteOffers N) G
  have hQ (q : Offer) (hq : q∈T) :
      G.toFinset.filter (fun e=>e∈q.edges)=q.edges.toFinset := by
    ext e
    simp only [mem_filter,List.mem_toFinset]
    exact ⟨And.right,fun he=>⟨eligible_iff_edges.mp (mem_filter.mp hq).2 _ he,he⟩⟩
  calc
    _ = ∑ e∈G.toFinset,∑ q∈T,if e∈q.edges then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro e _
      rw [←Finset.sum_filter]
      simp [edgeHitChoices,T]
    _ = ∑ q∈T,((G.toFinset.filter (fun e=>e∈q.edges)).card:ℝ) := by
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro q _
      rw [←Finset.sum_filter]
      simp
    _ = _ := by
      have h3 (q : Offer) (hq : q∈T) : ((G.toFinset.filter (fun e=>e∈q.edges)).card:ℝ)=3 := by
        rw [hQ q hq]
        change ((faceEdges q).card:ℝ)=3
        norm_num [faceEdges_card]
      rw [Finset.sum_congr rfl h3,Finset.sum_const,nsmul_eq_mul]
      ring

theorem off_thick_sharp_live_lower (N : ℕ) (hN : 12≤N) (i : ℕ) (G : Graph)
    (hSharp : sharedBFLBeforeStrips N canonicalBFLM longInjectiveGamma i G)
    (hHalf : longInjectiveDelta N i≤1/2) :
    ((G.toFinset.card:ℝ)*sharedBFLD N i)/6≤
      ((liveProposals (physicalCompleteOffers N) G).card:ℝ) := by
  let h := sharedBFLD N i
  let C := (G.toFinset.card:ℝ)
  have hRows := (sharedBFL_state_live hN (by norm_num [canonicalBFLM])
    (by norm_num [canonicalBFLM]) hSharp).2.2.2.2
  have hh : 0≤h := by unfold h sharedBFLD; positivity
  have hEach (e : Edge) (he : e∈G.toFinset) :
      h/2≤((edgeHitChoices (liveProposals (physicalCompleteOffers N) G) e).card:ℝ) := by
    have hp := hRows e (List.mem_toFinset.mp he)
    rw [←incidence_live_eq_tracking,incidence_eq_edgeHitChoices] at hp
    change |((edgeHitChoices (liveProposals (physicalCompleteOffers N) G) e).card:ℝ)-h|≤
      longInjectiveDelta N i*h at hp
    have hδ := mul_le_mul_of_nonneg_right hHalf hh
    linarith only [(abs_le.mp hp).1,hδ]
  have H := Finset.sum_le_sum (fun e he=>hEach e he)
  rw [Finset.sum_const,nsmul_eq_mul,off_thick_actual_live_incidence_mass] at H
  change C*h/6≤_
  change C*(h/2)≤_ at H
  linarith

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

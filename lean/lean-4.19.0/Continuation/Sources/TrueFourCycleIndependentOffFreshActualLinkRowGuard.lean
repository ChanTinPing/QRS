module

public import TrueFourCycleIndependentOffFreshActualLinkRowCard
public import TrueFourCycleIndependentOffPortableNativeClock
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators Matrix
noncomputable section

theorem off_fresh_physical_link_row_sum {G : Graph} (u : GraphVertex G)
    (hsort : ∀ e∈G.toFinset,e.1<e.2) (h : ℝ)
    (T : Finset Offer) (hLive : ∀ τ∈T,Eligible G τ) (hComplete : ∀ τ,Eligible G τ→τ∈T)
    (e : effectivePhysicalSpoke G u) :
    (∑ f,effectivePhysicalLink G u h e f) =
      (((physicalCatalog G T hLive).offers e.1).card:ℝ)/h := by
  rw [←off_fresh_normalized_spoke_link_eq]
  unfold offFreshNormalizedLink
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  rw [off_fresh_physical_link_row_card_eq u hsort T hLive hComplete e,
    degree_gate_physical_offers_card_exact,div_eq_mul_inv]
  have hEq : T.filter (fun τ => e.1.1∈τ.edges)=edgeHitChoices T e.1.1 := by
    ext τ
    simp [edgeHitChoices,mem_offerEdges]
  rw [hEq]

theorem off_fresh_physical_link_is_symmetric (G : Graph) (u : GraphVertex G) (h : ℝ)
    (e f : effectivePhysicalSpoke G u) :
    effectivePhysicalLink G u h e f=effectivePhysicalLink G u h f e := by
  unfold effectivePhysicalLink
  by_cases hE : offEndpoint u.1 e.1.1=offEndpoint u.1 f.1.1
  · simp [hE]
  · simp [hE,Ne.symm hE,edge_comm (offEndpoint u.1 e.1.1) (offEndpoint u.1 f.1.1)]

/-- The live rows of the same physical accepted prefix, transferred
to its spectral link. No precision is borrowed from the norm
bound; the row error is exactly the moving codegree width. -/
theorem off_fresh_portable_actual_link_row_error
    {N M i : ℕ} {η γ : ℝ} (G : Graph) (u : GraphVertex G)
    (hN : 12≤N) (hM : 3≤M) (hη : 0≤η) (hη1 : η≤1/2) (hMcut : 1/(M:ℝ)≤η)
    (hG : portableBFLBeforeStrips η N M γ i G)
    (hsort : ∀ e∈G.toFinset,e.1<e.2)
    (hBounds : ∀ e∈G,e.2<N) :
    let h := sharedBFLD N i
    let δ := bflSignedWeight M 1 0*sharedBFLζ N M γ i
    let B := effectivePhysicalLink G u h
    ∀ e, |(∑ f,B e f)-1|≤δ := by
  intro h δ B e
  let T := liveProposals (physicalCompleteOffers N) G
  let hw : ∀ τ∈T,Eligible G τ := fun _ hm=>(Finset.mem_filter.mp hm).2
  have hComplete : ∀ τ,Eligible G τ → τ∈T :=
    degree_gate_complete_pool_of_geometry N G hBounds
  change |(∑ f,effectivePhysicalLink G u h e f)-1|≤δ
  rw [off_fresh_physical_link_row_sum u hsort h T hw hComplete e,abs_sub_comm]
  exact off_portable_catalogue_normalized_row G hN hM hη hη1 hMcut hG e.1

#print axioms off_fresh_portable_actual_link_row_error
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

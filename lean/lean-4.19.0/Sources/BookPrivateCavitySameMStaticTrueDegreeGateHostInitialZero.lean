module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostCompleteInitialPay
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPrefixScoreBridge
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.TerminalDegreeAdaptive
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_actual_initial_energy_zero (N : ℕ) (hN : 3≤N) (base : Offer) :
    let g := physicalCompleteGraph N
    terminalVectorEnergy (lateDegreePredictor N g (lateDegreeRootPay N base g))=0 := by
  intro g
  let e₀ : Edge := (0,1)
  have he₀ : e₀∈g := Finset.mem_toList.mpr (mem_physicalCompleteEdges.mpr ⟨by decide,by dsimp [e₀]; omega⟩)
  let q := degreeGatePhysicalRootPay clockMeasure e₀.1 e₀.2 base (physicalCompleteOffers N) g
  have hSame (u y : Fin N) (hy : y∈lateDegreeHostRow N g u) : lateDegreeRootPay N base g u y=q := by
    have hY := (degree_physical_site_iff g u y).mp hy
    have he : canonicalEdge u.val y.val∈g := physicalCompleteGraph_pair N u y hY.1
    have hg := physicalCompleteGraph_labels N he
    have heCov : ∀ e∈g,degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers N) g=q :=
      fun e h=>degree_gate_actual_complete_predictor_constant clockMeasure N hN base e h e₀ he₀
    have hRoster : (liveProposals (physicalCompleteOffers N) g).Nonempty := by
      let t : Offer := ⟨0,1,2,by decide,by decide⟩
      refine ⟨t,mem_filter.mpr ⟨mem_physicalCompleteOffers.mpr ?_,eligible_iff_edges.mpr ?_⟩⟩
      · intro k hk
        simp only [t,faceVerts,Finset.mem_insert,Finset.mem_singleton] at hk
        rw [Finset.mem_range]
        rcases hk with rfl|rfl|rfl <;> omega
      · intro k hk
        simp only [t,Offer.edges,List.mem_cons,List.mem_nil_iff,or_false] at hk
        rcases hk with rfl|rfl|rfl
        all_goals exact Finset.mem_toList.mpr (mem_physicalCompleteEdges.mpr ⟨by decide,by omega⟩)
    unfold lateDegreeRootPay
    by_cases huv : u.val≤y.val
    · have H := heCov (canonicalEdge u.val y.val) he
      simpa only [canonicalEdge,min_eq_left huv,max_eq_right huv] using H
    · have hvu := le_of_not_ge huv
      have H := heCov (canonicalEdge u.val y.val) he
      rw [degree_gate_actual_root_pay_swap clockMeasure (physicalCompleteOffers N) g base u.val y.val hRoster]
      simpa only [canonicalEdge,min_eq_right hvu,max_eq_left hvu] using H
  have hRows (u : Fin N) : lateDegreeHostRow N g u=univ.erase u := by
    ext y
    unfold lateDegreeHostRow
    rw [degree_physical_site_iff,mem_erase]
    simp only [mem_univ,and_true]
    constructor
    · exact fun h=>h.1.symm
    · intro hy
      refine ⟨hy.symm,?_⟩
      change canonicalEdge u.val y.val∈g.toFinset
      exact List.mem_toFinset.mpr (physicalCompleteGraph_pair N u y hy.symm)
  have hPred : lateDegreePredictor N g (lateDegreeRootPay N base g)=fun _=>((N-1:ℕ):ℝ)*q := by
    funext u
    unfold lateDegreePredictor
    rw [sum_congr rfl (fun y hy=>hSame u y hy),sum_const,nsmul_eq_mul,hRows,
      card_erase_of_mem (mem_univ u),card_univ,Fintype.card_fin]
  rw [hPred]
  let c := ((N-1:ℕ):ℝ)*q
  have hN0 : (N:ℝ)≠0 := by positivity
  have hMean : terminalVectorMean (fun _ : Fin N=>c)=c := by
    unfold terminalVectorMean
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    field_simp
  simp [terminalVectorEnergy,hMean,c]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

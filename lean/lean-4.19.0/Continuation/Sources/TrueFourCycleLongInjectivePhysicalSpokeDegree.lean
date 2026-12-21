module

public import TrueFourCycleLongInjectiveSpokeCoords
public import TrueFourCycleLongInjectiveDegreeActual
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem longInjective_physical_spoke_degree (G : Graph) (hN : G.Nodup) (u : GraphVertex G) :
    Fintype.card (effectivePhysicalSpoke G u)=degree G u.val := by
  classical
  let S := G.toFinset.filter (fun e=>endpointOf e u.val)
  let E : effectivePhysicalSpoke G u ≃ ↥S :=
    { toFun := fun e=>⟨e.val.val,mem_filter.mpr ⟨e.val.property,e.property⟩⟩
      invFun := fun e=>⟨⟨e.val,(mem_filter.mp e.property).1⟩,(mem_filter.mp e.property).2⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  rw [Fintype.card_congr E,Fintype.card_coe]
  have hSet : S=(G.filter (incident u.val)).toFinset := by
    ext e
    simp only [S,mem_filter,List.mem_toFinset,List.mem_filter]
    simp only [incident,endpointOf,Bool.or_eq_true,decide_eq_true_eq]
    rw [eq_comm (a:=e.1) (b:=u.val),eq_comm (a:=e.2) (b:=u.val)]
  rw [hSet,List.toFinset_card_of_nodup (List.Nodup.filter _ hN)]
  simp [degree,List.countP_eq_length_filter]

theorem longInjective_spoke_sharp_accepted_degree (N : ℕ) (hN : 12≤N)
    (z : TrackingState) (hi : z.index≤sharedBFLH N) (hz : physicalCompleteStateOK N z)
    (hS : longInjectiveStripe N z) (hD : ¬longInjectiveDegreeBad N z) (u : GraphVertex z.graph) :
    |(Fintype.card (effectivePhysicalSpoke z.graph u):ℝ)/sharedBFLp N z.index-
      ((N-1:ℕ):ℝ)|<longInjectiveDegreeThreshold N z.index := by
  have H := longInjective_actual_live_row hN z hi hz hS
  have hSort : ∀ e∈z.graph.toFinset,e.1<e.2 :=
    fun e he=>(H.2.2.2.1 e (List.mem_toFinset.mp he)).1
  have hBound : ∀ e∈z.graph.toFinset,e.2<N :=
    fun e he=>(H.2.2.2.1 e (List.mem_toFinset.mp he)).2
  rw [longInjective_physical_spoke_degree z.graph H.1 u]
  by_contra! h
  exact hD ⟨hi,u.val,mem_range.mpr (graphVertex_lt_of_bounded hSort hBound u),h⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

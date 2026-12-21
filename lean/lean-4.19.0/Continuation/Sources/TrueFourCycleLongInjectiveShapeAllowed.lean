module

public import TrueFourCycleLongInjectiveShapeKeys
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem longInjective_native_full_left_allowed
    (N d k B L J a b : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hB : B≤k) (hJ : k+1+a+b≤J) (hD : J<d) (_hLong : L<a∨L<b)
    (z : OffShortNativeCompatibleSigma N d a b k G τ e) :
    degreeGateAllowedWord (liveProposals (physicalCompleteOffers N) G) e.val none
      ((longInjectiveForwardOfReverse z.2.val)++z.1.val.val.2.1.1) := by
  have he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G) :=
    mem_filter.mpr ⟨hComp e.property,List.mem_toFinset.mp e.property⟩
  have hM := off_short_native_compatible_graft_mem N d k B J J a b G base τ e hSort
    he hB hJ hD (by omega) (by omega) z
  have H := off_short_literal_ordered_union_read N d k B J J G base τ e hSort he _
    (mem_filter.mp hM).1
  exact H.2.2.1.1.1

theorem longInjective_frame_eq_of_readout
    {N k : ℕ} {G : Graph} {e : CutEdge G}
    {D : List (OffNativeTrunkStep G (liveProposals (physicalCompleteOffers N) G))}
    (F F' : LongInjectiveFixedFrame N k G e D)
    (hP : F.pivot=F'.pivot) (hB : F.birth=F'.birth)
    (hA : F.anchor=F'.anchor) (hL : F.leftStart=F'.leftStart) (hR : F.rightStart=F'.rightStart) :
    F=F' := by
  cases F
  cases F'
  cases hP
  cases hB
  cases hA
  cases hL
  cases hR
  rfl

theorem longInjective_role_choice_frame_recovers
    {N k : ℕ} {G : Graph} {e : CutEdge G}
    (t : LongInjectivePhysicalCountedTrunk N k G e)
    (hComp : G.toFinset⊆(physicalCompleteGraph N).toFinset)
    (hSort : ∀ f∈G.toFinset,f.1<f.2)
    (q : ↥(longInjectiveActualForkRoles t.pivot.val t.birth.val)) :
    let F := t.frame hComp hSort q
    (edge F.anchor F.leftStart,edge F.anchor F.rightStart,F.anchor)=q.val := by
  intro F
  have H := (longInjective_actual_fork_roles_mem _ _ q.val).mp q.property
  have hL : q.val.1∈G := longInjective_true_offer_edge_live N G t.birth.val t.birth.property _
    (List.mem_toFinset.mp (mem_erase.mp H.1).2)
  have hR : q.val.2.1∈G := longInjective_true_offer_edge_live N G t.birth.val t.birth.property _
    (List.mem_toFinset.mp (mem_erase.mp H.2.1).2)
  have hEL : endpointOf q.val.1 q.val.2.2 := by
    simpa [endpointOf,longInjectiveEdgeEnds,eq_comm] using H.2.2.1
  have hER : endpointOf q.val.2.1 q.val.2.2 := by
    simpa [endpointOf,longInjectiveEdgeEnds,eq_comm] using H.2.2.2
  exact Prod.ext
    (star_edge_offEndpoint _ _ (hSort _ (List.mem_toFinset.mpr hL)) hEL).1
    (Prod.ext (star_edge_offEndpoint _ _ (hSort _ (List.mem_toFinset.mpr hR)) hER).1 rfl)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

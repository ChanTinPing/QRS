module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldFibre
public import TrueFourCycleIndependentOffShortSoleAliasActualWheelSeedHost
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- A literal two-arm readout in the same accepted host. The output
is the actual stopped-bank entry; the last copy of the shared
initial exit is not an extra label. -/
theorem off_short_old_actual_distinct_cell_in_bank
    (N u : ℕ) (G : Graph) (σ : Offer) (x s t y : ℕ)
    (L R M : List ℕ) (A B : DegreeGateWord)
    (hG : G.Sublist (physicalCompleteGraph N))
    (hσ : σ∈liveProposals (physicalCompleteOffers N) G)
    (hFace : faceEdges σ={edge x s,edge x t,edge s t})
    (hL : OffShortAliasRimTrace x s L A) (hR : OffShortAliasRimTrace x t R B)
    (hA : ∀ q∈A,q.1∈liveProposals (physicalCompleteOffers N) G)
    (hB : ∀ q∈B,q.1∈liveProposals (physicalCompleteOffers N) G)
    (hX₁ : x∉s::L) (hX₂ : x∉t::R)
    (hY₁ : (s::L).getLast?=some y) (hY₂ : (t::R).getLast?=some y)
    (hJoin : offShortAliasJoinedRim (s::L) (t::R)=s::M++[t])
    (hLen : (s::M++[t]).length=u) (hInside : ∀ j∈x::s::M++[t],j<N)
    (hM : 0<M.length) (hRim : (s::M++[t]).Nodup) (hX : x∉s::M++[t]) :
    ∃ q∈offShortAliasFixedLiveWheelBank N u false,
      List.ofFn (fun i=>(q i).val)=x::s::M++[t] ∧
      offShortAliasFixedSeed N u false q⊆G.toFinset := by
  have hHost := off_short_alias_distinct_exit_seed_in_host N G σ x s t y L R M A B
    hσ hFace hL hR hA hB hX₁ hX₂ hY₁ hY₂ hJoin
  obtain ⟨q,hQ,hLive,hCard,_⟩ := off_short_alias_encode_distinct_host_seed N u G x s t M
    hG hLen hInside hM hRim hX hHost
  exact ⟨q,off_short_alias_fixed_live_wheel_bank_member N u G false q hG hLive hCard,hQ,hLive⟩

theorem off_short_old_actual_shared_cell_in_bank
    (N u : ℕ) (G : Graph) (σ : Offer) (x s t z y : ℕ)
    (L R M : List ℕ) (A B : DegreeGateWord)
    (hG : G.Sublist (physicalCompleteGraph N))
    (hσ : σ∈liveProposals (physicalCompleteOffers N) G)
    (hFace : faceEdges σ={edge x s,edge x z,edge s z})
    (hL : OffShortAliasRimTrace x s L A) (hR : OffShortAliasRimTrace x s R B)
    (hA : ∀ q∈A,q.1∈liveProposals (physicalCompleteOffers N) G)
    (hB : ∀ q∈B,q.1∈liveProposals (physicalCompleteOffers N) G)
    (hX₁ : x∉s::L) (hX₂ : x∉s::R)
    (hY₁ : (s::L).getLast?=some y) (hY₂ : (s::R).getLast?=some y)
    (hJoin : offShortAliasJoinedRim (s::L) (s::R)=(s::M++[t])++[s])
    (hLen : (s::M++[t]).length+1=u) (hInside : ∀ j∈x::z::s::M++[t],j<N)
    (hM : 0<M.length) (hRim : (s::M++[t]).Nodup)
    (hX : x∉s::M++[t]) (hZ : z∉s::M++[t]) (hzx : z≠x) :
    ∃ q∈offShortAliasFixedLiveWheelBank N u true,
      List.ofFn (fun i=>(q i).val)=x::z::s::M++[t] ∧
      offShortAliasFixedSeed N u true q⊆G.toFinset := by
  have hHost := off_short_alias_shared_exit_seed_in_host N G σ x s t z y L R M A B
    hσ hFace hL hR hA hB hX₁ hX₂ hY₁ hY₂ hJoin
  obtain ⟨q,hQ,hLive,hCard,_⟩ := off_short_alias_encode_shared_host_seed N u G x z s t M
    hG hLen hInside hM hRim hX hZ hzx hHost
  exact ⟨q,off_short_alias_fixed_live_wheel_bank_member N u G true q hG hLive hCard,hQ,hLive⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

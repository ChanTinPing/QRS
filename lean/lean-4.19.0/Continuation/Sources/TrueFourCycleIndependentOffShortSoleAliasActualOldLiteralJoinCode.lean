module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldCompactLineShape
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- One literal admitted different-exit cell produces its actual
ordered wheel code with no separate compact-line premise. -/
theorem off_short_old_distinct_literal_join_live_code
    (N : ℕ) (G : Graph) (σ : Offer) (x s t y : ℕ)
    (A B : DegreeGateWord) (L R : List ℕ)
    (hG : G.Sublist (physicalCompleteGraph N))
    (hσ : σ∈liveProposals (physicalCompleteOffers N) G)
    (hFace : faceEdges σ={edge x s,edge x t,edge s t})
    (hL : OffShortAliasRimTrace x s L A) (hR : OffShortAliasRimTrace x t R B)
    (hA : ∀ q∈A,q.1∈liveProposals (physicalCompleteOffers N) G)
    (hB : ∀ q∈B,q.1∈liveProposals (physicalCompleteOffers N) G)
    (hY₁ : (s::L).getLast?=some y) (hY₂ : (t::R).getLast?=some y)
    (hX₁ : x∉s::L) (hX₂ : x∉t::R)
    (hLong : 2≤L.length+R.length)
    (hND : (offShortAliasJoinedRim (s::L) (t::R)).Nodup)
    (hX : x∉offShortAliasJoinedRim (s::L) (t::R)) :
    let u := 1+L.length+R.length
    ∃ q∈offShortAliasFixedLiveWheelBank N u false,
      List.ofFn (fun i=>(q i).val)=x::offShortAliasJoinedRim (s::L) (t::R) ∧
      offShortAliasFixedSeed N u false q⊆G.toFinset := by
  intro u
  obtain ⟨M,hJ,hM,hLen⟩ :=
    off_short_old_actual_distinct_compact_line s t y L R hY₁ hY₂ hLong
  rw [hJ] at hND hX
  have hHost := off_short_alias_distinct_exit_seed_in_host N G σ x s t y L R M A B
    hσ hFace hL hR hA hB hX₁ hX₂ hY₁ hY₂ hJ
  rw [hJ]
  exact off_short_old_fixed_distinct_seed_live_code N u G x s t M
    hG hLen hM hND hX hHost

/-- The same pointwise code with a genuine common exit; the single
missing σ corner occupies exactly the slot freed by closure. -/
theorem off_short_old_shared_literal_join_live_code
    (N : ℕ) (G : Graph) (σ : Offer) (x s z y : ℕ)
    (A B : DegreeGateWord) (L R : List ℕ)
    (hG : G.Sublist (physicalCompleteGraph N))
    (hσ : σ∈liveProposals (physicalCompleteOffers N) G)
    (hFace : faceEdges σ={edge x s,edge x z,edge s z})
    (hL : OffShortAliasRimTrace x s L A) (hR : OffShortAliasRimTrace x s R B)
    (hA : ∀ q∈A,q.1∈liveProposals (physicalCompleteOffers N) G)
    (hB : ∀ q∈B,q.1∈liveProposals (physicalCompleteOffers N) G)
    (hY₁ : (s::L).getLast?=some y) (hY₂ : (s::R).getLast?=some y)
    (hX₁ : x∉s::L) (hX₂ : x∉s::R)
    (hLong : 3≤L.length+R.length)
    (hND : (offShortAliasJoinedRim (s::L) (s::R)).dropLast.Nodup)
    (hX : x∉(offShortAliasJoinedRim (s::L) (s::R)).dropLast)
    (hZ : z∉(offShortAliasJoinedRim (s::L) (s::R)).dropLast) (hzx : z≠x) :
    let u := 1+L.length+R.length
    ∃ q∈offShortAliasFixedLiveWheelBank N u true,
      List.ofFn (fun i=>(q i).val)=x::z::(offShortAliasJoinedRim (s::L) (s::R)).dropLast ∧
      offShortAliasFixedSeed N u true q⊆G.toFinset := by
  intro u
  obtain ⟨t,M,hJ,hDrop,hM,hLen⟩ :=
    off_short_old_actual_shared_compact_line s y L R hY₁ hY₂ hLong
  rw [hDrop] at hND hX hZ
  have hHost := off_short_alias_shared_exit_seed_in_host N G σ x s t z y L R M A B
    hσ hFace hL hR hA hB hX₁ hX₂ hY₁ hY₂ hJ
  rw [hDrop]
  exact off_short_old_fixed_shared_seed_live_code N u G x s t z M
    hG hLen hM hND hX hZ hzx hHost

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

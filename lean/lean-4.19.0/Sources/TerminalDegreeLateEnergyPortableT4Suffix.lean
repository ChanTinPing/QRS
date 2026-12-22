module

public import TerminalDegreeLateEnergyPortableT4Lower
public import TerminalDegreeLateEnergyPortableCatalogue
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw JSP960.BookSingleSurvival
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly
open Catalog WitnessMass OffPathEnvelope FirstMoment PrefixMixture PrefixExpectation AnnealFixed GlobalRankLaw RankPermutation SpreadFromGuard IntegerCut PairScore
open Filter
open scoped Topology BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

set_option maxHeartbeats 1200000 in
theorem t4_portable_cut_suffix_sandwich {a η : ℝ} (ha : 0<a) (hη : 0<η) (hη1 : η≤1/2) (haη : a≤2*η)
    (j k : ℕ) (hj : 3≤2^(j+1)) (hSize : 1≤(2*η)*((2^j-1:ℕ):ℝ))
    (hk : 8≤((a/4)/(2*((2^(j+1):ℕ):ℝ)))*(k:ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : Graph),
      let H := actualCut η n
      let D := actualCodegreeTarget η n
      CompleteAcceptedAt n H G →
      (∀ e∈G.toFinset, |((edgeHitChoices (liveProposals (physicalCompleteOffers n) G) e).card:ℝ)-D|
        ≤(n:ℝ)^(-a)*D) →
      wheelGuard n H (2^(j+1)-3) (n.choose 2:ℝ) ((n:ℝ)^(-a/4)) H G →
      ∀ (F : Finset Edge), F⊆G.toFinset → 2≤F.card →
      ∀ (v : ℕ) (labels : Fin v→ℕ),
      let U := Finset.univ.image labels
      (∀ e∈F,e.1∈U ∧ e.2∈U) →
      (∀ t : Offer,¬faceEdges t⊆F) →
      ∀ d : ℕ,0<d →
      let ε := 3*(n:ℝ)^(-a/4)
      let B := ⌊2*D⌋₊
      (1-ε)^F.card*(benchmark D 1)^F.card-t4Risk F U labels d n B D G ≤
        t4SuffixProbability (physicalCompleteOffers n) F G ∧
      t4SuffixProbability (physicalCompleteOffers n) F G ≤
        (1+ε)^F.card*(benchmark D 1)^F.card+t4Risk F U labels d n B D G := by
  classical
  filter_upwards [degree_late_arbitrary_cut_catalogue_min_fuel ha hη hη1 haη j k hj hSize hk,
    eventually_ge_atTop (12:ℕ)] with n hc hn
  intro G H D hq hRow hW F hF hN v labels U hKnown hFree d hd ε B
  let T := physicalCompleteOffers n
  let os := suffixCatalog T G
  let hw := suffixCatalog_eligible T G
  let Root := {e // e∈F}
  let e (r : Root) : CutEdge G := ⟨r.1,hF r.2⟩
  have hNe : F.Nonempty := Finset.card_pos.mp (by omega)
  let : Nonempty Root := ⟨⟨hNe.choose,hNe.choose_spec⟩⟩
  have hIn (t : Offer) (ht : t∈os.toFinset) : t∈T := by
    have hx : t∈liveProposals T G := by simpa [os,suffixCatalog] using ht
    exact (Finset.mem_filter.mp hx).1
  obtain ⟨hND,hM,hGeo⟩ := complete_accepted_geometry hq
  have hSort (e : Edge) (he : e∈G.toFinset) : e.1<e.2 := (hGeo e (List.mem_toFinset.mp he)).1
  have hVert : ∀ t∈os,∀ x∈faceVerts t,x<n := by
    intro t ht x hX
    exact Finset.mem_range.mp ((mem_physicalCompleteOffers.mp (hIn t (List.mem_toFinset.mpr ht))) hX)
  have hDC : wheelCutDensity n (n.choose 2:ℝ) H=D := by
    unfold D actualCodegreeTarget
    rw [←wheel_completeMass_choose,←lowerCommonM₀_matches_completeMass]
    rfl
  have hRow' := hRow
  rw [← hDC] at hRow'
  have hC := hc G hq hRow' hW Root d 0 hd
  rw [hDC] at hC
  obtain ⟨hC,fuel,_,hF0,hD0,hRest⟩ := hC
  obtain ⟨hSite,hPriv⟩ := hRest e
  have hDpos : 0<D := by
    have hh := wheel_integerCut_corridor hn hη.le hη1 H le_rfl
    rw [←wheel_completeMass_choose,←lowerCommonM₀_matches_completeMass] at hh
    exact (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega) : (0:ℝ)<n) _).trans_le hh.2.2.1
  apply t4_host_suffix_sandwich T G F hF hN hND U labels rfl
    (fun e he=>hSort e (hF he)) hKnown hFree d n B D ε hDpos hVert hC fuel hF0 hD0 hSite
  have hCard : Fintype.card Root=F.card := Fintype.card_coe F
  dsimp only at hPriv
  rw [hCard] at hPriv
  exact hPriv

#print axioms t4_portable_cut_suffix_sandwich
end
end JSP960.BookPrivateCavity.SameM

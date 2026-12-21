module

public import TerminalDegreeLateEnergyPortableMinFuel
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival
open MeasureTheory Set Filter Topology JSP960.BookPrivateCavity
open Catalog Replay Eager PrefixMixture DepthReady FuelChoice PreparedCalibration PriorCompetition PathLayout
open JSP960.CodegreeMomentAssembly JSP960.BookSingleSurvival.JointRankLaw
open WitnessMass OffPathEnvelope FirstMoment PrefixExpectation AnnealFixed GlobalRankLaw RankPermutation SpreadFromGuard IntegerCut PairScore
open scoped ENNReal BigOperators Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
universe u
theorem degree_late_arbitrary_cut_catalogue_min_fuel {a η : ℝ} (ha : 0<a)
    (hη : 0<η) (hη1 : η≤1/2) (haη : a≤2*η)
    (j k : ℕ) (hj : 3≤2^(j+1)) (hSize : 1≤(2*η)*((2^j-1:ℕ):ℝ))
    (hk : 8≤((a/4)/(2*((2^(j+1):ℕ):ℝ)))*(k:ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : Graph),
    let H := JSP960.BookSingleSurvival.IntegerCut.actualCut η n
    let D := wheelCutDensity n (n.choose 2:ℝ) H
    CompleteAcceptedAt n H G →
    (∀ e∈G.toFinset, |((edgeHitChoices (liveProposals (physicalCompleteOffers n) G) e).card:ℝ)-D|
      ≤(n:ℝ)^(-a)*D) →
    wheelGuard n H (2^(j+1)-3) (n.choose 2:ℝ) ((n:ℝ)^(-a/4)) H G →
    let T := physicalCompleteOffers n
    let os := suffixCatalog T G
    let hw := suffixCatalog_eligible T G
    let ε := 3*(n:ℝ)^(-a/4)
    let B := ⌊2*D⌋₊
    ∀ (Root : Type u) [Fintype Root] [DecidableEq Root] [Nonempty Root] (d minFuel : ℕ),0<d →
      (∀ e : CutEdge G,((physicalCatalog G os.toFinset hw).offers e).card≤B) ∧
      ∃ fuel : ℕ, minFuel≤fuel+1 ∧
        Fintype.card (OfferType os)≤fuel+1 ∧ d≤fuel+1 ∧
        ∀ (e : Root→CutEdge G),
        (∀ X : Layout Root os fuel,
          (X.stem++X.left).length≤d → (X.stem++X.right).length≤d →
          ∀ get : Address Root G os fuel→ℝ,
          pathConditions get (fuel+1) (rootCall X.r {e X.r}) 1 (X.stem++X.left) →
          pathConditions get (fuel+1) (rootCall X.s {e X.s}) 1 (X.stem++X.right) →
          SiteCalibrated X (fun r=>{e r}) D (fuel+1)) ∧
        let Q := benchmark D 1
        let mass := ∏ tag : Root,(callMass (rootCall (L:=fuel) (os:=os) tag {e tag}) (fuel+1) 1).toReal
        (1-ε)^(Fintype.card Root)*Q^(Fintype.card Root)≤mass ∧ mass≤(1+ε)^(Fintype.card Root)*Q^(Fintype.card Root) := by
  classical
  filter_upwards [degree_late_arbitrary_cut_local_cavity_min_fuel ha hη hη1 haη j k hj hSize hk] with n hc
  intro G H D hq hRow hW
  dsimp only
  intro Root iF iD iN d minFuel hd
  let T := physicalCompleteOffers n
  let os := suffixCatalog T G
  let hw := suffixCatalog_eligible T G
  obtain ⟨_,_,hGeo⟩ := complete_accepted_geometry hq
  have hPool (t : Offer) (ht : Eligible G t) : t∈os.toFinset := by
    have htT : t∈T := physicalCompleteStateOK_pool hq ht
    have hh : t∈liveProposals T G := Finset.mem_filter.mpr ⟨htT,ht⟩
    simpa [os,suffixCatalog] using hh
  have hSort (e : Edge) (he : e∈G.toFinset) : e.1<e.2 := (hGeo e (List.mem_toFinset.mp he)).1
  have hBound (e : Edge) (he : e∈G.toFinset) : e.2<n := (hGeo e (List.mem_toFinset.mp he)).2
  have hNE : os.toFinset = liveProposals T G := by simp [os,suffixCatalog]
  have hRow' (w : Edge) (hw' : w∈G.toFinset) :
      |((edgeHitChoices os.toFinset w).card:ℝ)-D|≤(n:ℝ)^(-a)*D := by
    rw [hNE]
    exact hRow w hw'
  exact hc G os hw hPool hSort hBound
    hRow' hW Root d minFuel hd

#print axioms degree_late_arbitrary_cut_catalogue_min_fuel
end
end JSP960.BookPrivateCavity.SameM

module


public import BookPrivateCavitySameMStaticPositiveRootTemplateDegreeInput
public import BookSingleSurvivalFuelChoice
public import BookPrivateCavitySameMStaticPositiveT4HostRank
public import BookPrivateCavityIntegerBanned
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

theorem degree_late_local_cavity_min_fuel {Root : Type u} [Fintype Root] [DecidableEq Root]
    (g : Graph) (os : List Offer) (hw : ∀ a∈os.toFinset,Eligible g a)
    (d B minFuel : ℕ) (hd : 0<d)
    (D r δ P γ ε : ℝ) (hD : 0<D) (hr0 : 0<r) (hr1 : r<1/4)
    (hδ : 0≤δ) (hP : 0≤P)
    (hE : (Root→CutEdge g) → ∀ t∈Icc 0 (normalizedFinalTime D), ‖NormedSpace.exp ((-t) •
      physicalTransition g os.toFinset hw D)‖ ≤ P)
    (hCount : ∀ a : CutEdge g,((physicalCatalog g os.toFinset hw).offers a).card ≤ B)
    (hForce : ∀ a : CutEdge g,|1 - (((physicalCatalog g os.toFinset hw).offers a).card:ℝ)/D|≤δ)
    (hMin : ∀ a : CutEdge g,2≤((physicalCatalog g os.toFinset hw).offers a).card)
    (hSmall : P * normalizedFinalTime D *
        (δ + ((B:ℝ)/D) * (3 * (8 * normalizedFinalTime D / D) + 400 * r^2)) +
        8 * normalizedFinalTime D / D < r)
    (hγ : 0≤γ) (hγsq : γ^2≤(9:ℝ)/8) (hγgap : Real.exp r/(1-r)<γ)
    (hε : 2*r<ε) (hε1 : ε≤1) :
    ∃ fuel : ℕ, minFuel≤fuel+1 ∧
      Fintype.card (OfferType os) ≤ fuel+1 ∧ d≤fuel+1 ∧
      ∀ (e : Root→CutEdge g),
      (∀ X : Layout Root os fuel,
        (X.stem++X.left).length≤d → (X.stem++X.right).length≤d →
        ∀ get : Address Root g os fuel→ℝ,
        pathConditions get (fuel+1) (rootCall X.r {e X.r}) 1 (X.stem++X.left) →
        pathConditions get (fuel+1) (rootCall X.s {e X.s}) 1 (X.stem++X.right) →
        SiteCalibrated X (fun r=>{e r}) D (fuel+1)) ∧
      let Q := benchmark D 1
      let mass := ∏ tag : Root,(callMass (rootCall (L:=fuel) (os:=os) tag {e tag}) (fuel+1) 1).toReal
      (1-ε)^(Fintype.card Root)*Q^(Fintype.card Root)≤mass ∧ mass≤(1+ε)^(Fintype.card Root)*Q^(Fintype.card Root) := by
  classical
  obtain ⟨fuel,hFuel,hDepth,hN,hPair,hFail,hErr⟩ := exists_fuel_for_local_cavity
    (Fintype.card (OfferType os)+minFuel) d B D r γ ε hD hr1 hγgap hε
  refine ⟨fuel,by omega,by omega,hDepth,?_⟩
  intro e
  let C := physicalCatalog g os.toFinset hw
  have hB₀ : 0≤(B:ℝ) := by positivity
  have hB (a : CutEdge g) : ((C.offers a).card:ℝ)≤B := by exact_mod_cast hCount a
  have hCnt (a : CutEdge g) : ((C.offers a).card:ℝ)/D≤(B:ℝ)/D :=
    div_le_div_of_nonneg_right (hB a) hD.le
  obtain ⟨M,hM,hV,_,_⟩ := exists_continuous_pairedOnUnit C hB₀ hB
  have hchild := cutCatalog_child_nonempty (os.toFinset.attach)
    (physicalFace g os.toFinset hw) (physicalFace_card g os.toFinset hw) hMin
  have hWin : ∀ s∈Icc 0 (normalizedFinalTime D),‖incZ C M D s‖+‖incU C M D s‖≤r :=
    fun s hs=>(true_cavity_logtime_stable C (cutCatalog_incidence _ _ _) hchild M hM hV
      hD hr0 hr1.le hδ (div_nonneg hB₀ hD.le) hP (hE e) hCnt hForce hSmall s hs).trans hSmall.le
  let tags : List Root := Finset.univ.toList
  have hAll := all_actual_calibration (L:=fuel) (fuel:=fuel+1) (d:=d)
    (by omega) (by omega) hd tags (fun tag=>{e tag}) (fun _=>Finset.card_singleton _)
    hw C rfl M hM hV hchild hD (by linarith) hB₀ hB hWin hγ hγsq hN hPair hFail 1 (by norm_num)
  refine ⟨hAll.1,?_⟩
  dsimp only
  have hDepth' : fuel+1=0 ∨ fuel+1-1≤fuel := Or.inr (by omega)
  have hErr' : 2*r*benchmark D 1 + ((B:ℝ)/D*D)*
    ((2*((B:ℝ)/D*D))^(fuel+1)/((fuel+1+1).factorial:ℝ)) ≤ ε*benchmark D 1 := by
    simpa only [depthEnvelope,div_mul_cancel₀ _ hD.ne'] using hErr
  have hFrac := canonical_private_book_calibrated (L:=fuel) hw tags e (fuel+1) hDepth'
    hD hr0 hr1.le hδ (div_nonneg hB₀ hD.le) hP (hE e) hCnt hForce hMin hSmall hErr' hε1
  have ht : tags.toFinset = Finset.univ := by ext x; simp [tags]
  dsimp only at hFrac
  rw [ht,Finset.card_univ] at hFrac
  have hp := t4_root_product_real (L:=fuel) (os:=os) (fun tag=>{e tag}) (fuel+1) 1
  change _ = _ at hp
  rw [hp] at hFrac
  have hQ := pow_pos (benchmark_pos hD.le (by norm_num : (0:ℝ)≤1)) (Fintype.card Root)
  exact ⟨(le_div_iff₀ hQ).mp hFrac.1,(div_le_iff₀ hQ).mp hFrac.2⟩

set_option maxHeartbeats 1200000 in
theorem degree_late_actual_cut_local_cavity_min_fuel {a : ℝ} (ha : 0<a) (haε : a≤2*(1/10000000000:ℝ)) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (g : Graph) (os : List Offer) (_hw : ∀ t∈os.toFinset,Eligible g t),
      let x := (N:ℝ)
      let H := JSP960.BookSingleSurvival.IntegerCut.actualCut (1/10000000000:ℝ) N
      let D := wheelCutDensity N (N.choose 2:ℝ) H
      let ε := 3*x^(-a/4)
      (∀ t,Eligible g t → t∈os.toFinset) →
      (∀ e∈g.toFinset,e.1<e.2) → (∀ e∈g.toFinset,e.2<N) →
      (∀ e∈g.toFinset,|((edgeHitChoices os.toFinset e).card:ℝ)-D|≤x^(-a)*D) →
      wheelGuard N H (2^(33+1)-3) (N.choose 2:ℝ) (x^(-a/4)) H g →
      ∀ (Root : Type u) [Fintype Root] [DecidableEq Root] [Nonempty Root] (d minFuel : ℕ),0<d →
      let B := ⌊2*D⌋₊
      (∀ e : CutEdge g,((physicalCatalog g os.toFinset _hw).offers e).card≤B) ∧
      ∃ fuel : ℕ, minFuel≤fuel+1 ∧
        Fintype.card (OfferType os)≤fuel+1 ∧ d≤fuel+1 ∧
        ∀ (e : Root→CutEdge g),
        (∀ X : Layout Root os fuel,
          (X.stem++X.left).length≤d → (X.stem++X.right).length≤d →
          ∀ get : Address Root g os fuel→ℝ,
          pathConditions get (fuel+1) (rootCall X.r {e X.r}) 1 (X.stem++X.left) →
          pathConditions get (fuel+1) (rootCall X.s {e X.s}) 1 (X.stem++X.right) →
          SiteCalibrated X (fun r=>{e r}) D (fuel+1)) ∧
        let Q := benchmark D 1
        let mass := ∏ tag : Root,(callMass (rootCall (L:=fuel) (os:=os) tag {e tag}) (fuel+1) 1).toReal
        (1-ε)^(Fintype.card Root)*Q^(Fintype.card Root)≤mass ∧ mass≤(1+ε)^(Fintype.card Root)*Q^(Fintype.card Root) := by
  have hcast : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsem := eventually_sharedIntegerCut_semigroup ha (show 0<a/16 by positivity) (by linarith)
  have hSt := hcast.eventually (eventually_banned_scalar_stability ha)
  have hLog := hcast.eventually (Asymptotics.IsLittleO.bound (isLittleO_log_rpow_atTop
    (show 0<a/16 by positivity)) (show (0:ℝ)<1 by norm_num))
  have hD4 := hcast.eventually ((tendsto_rpow_atTop ha).eventually_ge_atTop 4)
  have hr := (tendsto_rpow_neg_atTop (show 0<a/4 by positivity)).comp hcast
  have hR := hr.eventually (Iio_mem_nhds (show (0:ℝ)<1/4 by norm_num))
  have hγ : Tendsto (fun N : ℕ=>Real.exp ((N:ℝ)^(-a/4))/(1-(N:ℝ)^(-a/4))) atTop (𝓝 1) := by
    have hr' : Tendsto (fun N : ℕ=>(N:ℝ)^(-a/4)) atTop (𝓝 0) := by
      simpa only [neg_div, Function.comp_def] using hr
    have hQuotient := (Real.continuous_exp.continuousAt.tendsto.comp hr').div
      (tendsto_const_nhds.sub hr') (by norm_num : (1:ℝ)-0≠0)
    rw [Real.exp_zero, sub_zero, div_one] at hQuotient
    exact hQuotient
  have hg := hγ.eventually (Iio_mem_nhds (show (1:ℝ)<26/25 by norm_num))
  filter_upwards [hsem,hSt,hLog,hD4,hR,hg,eventually_ge_atTop (12:ℕ)] with N hSem hSmall hLogN hDN hRN hG hn
  intro g os hw x H D ε hPool hsort hbound hrow hwheel Root iF iD iN d minFuel hd B
  have hx : 0<x := by dsimp [x]; positivity
  have hx1 : 1≤x := by dsimp [x]; exact_mod_cast (show 1≤N by omega)
  have hx3 : 3≤x := by dsimp [x]; exact_mod_cast (show 3≤N by omega)
  have hScale := wheel_integerCut_corridor hn (show 0≤(1/10000000000:ℝ) by norm_num)
    (by norm_num) H (show H≤_ by rfl)
  have hDlo : x^a≤D := (Real.rpow_le_rpow_of_exponent_le hx1 haε).trans hScale.2.2.1
  have hDhi : D≤x := hScale.2.2.2
  have hD0 : 0<D := (Real.rpow_pos_of_pos hx _).trans_le hDlo
  have hS0 := (normalizedFinalTime_pos hD0).le
  rw [Real.norm_of_nonneg (Real.log_nonneg hx1),Real.norm_of_nonneg (Real.rpow_nonneg hx.le _),one_mul] at hLogN
  have hS := (normalizedFinalTime_le_log hx3 hD0 hDhi).trans hLogN
  let P := x^(a/16)
  let δ := x^(-a)
  let r := x^(-a/4)
  have hP : 0≤P := by positivity
  have hδ : 0≤δ := by positivity
  have hBd := hSmall D (normalizedFinalTime D) P δ 0 hDlo hS0 hS hP le_rfl hδ le_rfl le_rfl (by positivity)
  simp only [zero_div,add_zero,mul_zero,Real.exp_zero,mul_one] at hBd
  obtain ⟨hCnt,hFr,hMin⟩ := physical_counts_from_live_guard g os.toFinset hw hD0 hBd.2.1
    (hDN.trans hDlo) hrow
  have hC (v : CutEdge g) : ((physicalCatalog g os.toFinset hw).offers v).card≤B :=
    Nat.le_floor ((div_le_iff₀ hD0).mp (hCnt v))
  change (N:ℝ)^(-(a/4)) < (1:ℝ)/4 at hRN
  have hr0 : 0<r := Real.rpow_pos_of_pos hx _
  have hr1 : r<1/4 := by dsimp [r,x]; rw [neg_div]; exact hRN
  refine ⟨hC,degree_late_local_cavity_min_fuel g os hw d B minFuel hd D r δ P (26/25) ε hD0
    hr0 hr1
    hδ hP (fun e t ht=>hSem g os hw hPool hsort hbound hrow hwheel (e (Classical.choice iN)) t ht)
      hC hFr hMin ?_ (by norm_num) (by norm_num)
      (by simpa only [Set.mem_Iio] using hG) (by change 2*r<3*r; linarith) ?_⟩
  · have hB : (B:ℝ)/D≤2 := (div_le_iff₀ hD0).mpr (Nat.floor_le (by positivity))
    exact (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_right hB (by positivity)) _) (by positivity)) _).trans_lt hBd.2.2.2.2
  · change 3*r≤1
    linarith


theorem degree_late_actual_cut_catalogue_min_fuel {a : ℝ} (ha : 0<a)
    (haη : a≤2*sharedCutEta) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : Graph), t4ActualGood n a (lowerCommonSteps n) G →
    let T := physicalCompleteOffers n
    let os := suffixCatalog T G
    let hw := suffixCatalog_eligible T G
    let D := lowerCommonD n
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
  have ha' : a≤2*(1/10000000000:ℝ) := haη
  filter_upwards [degree_late_actual_cut_local_cavity_min_fuel ha ha'] with n hc
  intro G hG
  dsimp only
  intro Root iF iD iN d minFuel hd
  let T := physicalCompleteOffers n
  let os := suffixCatalog T G
  let hw := suffixCatalog_eligible T G
  let D := lowerCommonD n
  obtain ⟨⟨_,hq,hRow⟩,_⟩ := hG.1
  obtain ⟨_,_,hGeo⟩ := complete_accepted_geometry hq
  have hPool (t : Offer) (ht : Eligible G t) : t∈os.toFinset := by
    have htT : t∈T := physicalCompleteStateOK_pool hq ht
    have hh : t∈liveProposals T G := Finset.mem_filter.mpr ⟨htT,ht⟩
    simpa [os,suffixCatalog] using hh
  have hSort (e : Edge) (he : e∈G.toFinset) : e.1<e.2 := (hGeo e (List.mem_toFinset.mp he)).1
  have hBound (e : Edge) (he : e∈G.toFinset) : e.2<n := (hGeo e (List.mem_toFinset.mp he)).2
  have hNE : os.toFinset = liveProposals T G := by simp [os,suffixCatalog]
  have hW : wheelGuard n (lowerCommonSteps n) (2^(33+1)-3) (n.choose 2:ℝ)
      ((n:ℝ)^(-a/4)) (lowerCommonSteps n) G := by
    right
    intro u j hj
    exact (hG.2.resolve_left (lt_irrefl _)) u j
      (hj.trans (by norm_num [sharedWheelOrder]))
  have hRow' (w : Edge) (hw' : w∈G.toFinset) :
      |((edgeHitChoices os.toFinset w).card:ℝ)-D|≤(n:ℝ)^(-a)*D := by
    dsimp [D]
    rw [hNE,lowerCommonD_matches_wheelDensity,←lowerCommonM₀_matches_completeMass]
    exact hRow w hw'
  have hD' : D = wheelCutDensity n (n.choose 2 : ℝ) (IntegerCut.actualCut (1/10000000000) n) := by
    change D = wheelCutDensity n (lowerCommonM₀ n) (lowerCommonSteps n)
    rfl
  have hResult := hc G os hw hPool hSort hBound
    (by simpa only [← hD'] using hRow') hW Root d minFuel hd
  simpa only [← hD'] using hResult

#print axioms degree_late_actual_cut_catalogue_min_fuel

end
end JSP960.BookPrivateCavity.SameM

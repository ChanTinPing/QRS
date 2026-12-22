module


public import BookPrivateCavitySameMStaticPositiveT4Risk
public import BookPrivateCavitySameMStaticPositiveT4Numerics
public import BookSingleSurvivalSpreadFromGuard
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw JSP960.BookSingleSurvival
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly
open Catalog WitnessMass OffPathEnvelope FirstMoment PrefixMixture PrefixExpectation AnnealFixed GlobalRankLaw RankPermutation SpreadFromGuard IntegerCut PairScore
open Filter
open scoped Topology BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def t4ActualGood (n : ℕ) (a : ℝ) (i : ℕ) (G : Graph) : Prop :=
  (canonicalLiveRowGuard n ((n:ℝ)^(-a)) i G ∧ (t4PairCutGood n a i G ∧ t4DegreeCutGood n i G)) ∧
    wheelGuard n (lowerCommonSteps n) (sharedWheelOrder-3) (lowerCommonM₀ n) ((n:ℝ)^(-a/4)) i G

theorem t4_unit_prefix_equality (T : Finset Offer) (good : ℕ→Graph→Prop) (n i : ℕ) (g : Graph) :
    guardedQueryMass T ∅ good (fun _=>1) n i g=guardedSeedSurvival T ∅ good n i g := by
  induction n generalizing i g with
  | zero => rfl
  | succ n ih => simp [guardedQueryMass,guardedSeedSurvival,ih]

theorem t4_actual_good_pass {a : ℝ} (ha0 : 0<a) (ha : a<canonicalBFLGamma)
    (q : ℝ) (hq : 0≤q) :
    ∀ᶠ n : ℕ in atTop,
      1-5*(n:ℝ)^(-q) ≤ guardedSeedSurvival (physicalCompleteOffers n) ∅
        (t4ActualGood n a) (lowerCommonSteps n) 0 (physicalCompleteGraph n) := by
  filter_upwards [t4_eventually_cut_gate ha0 ha q hq] with n he
  let T := physicalCompleteOffers n
  let H := lowerCommonSteps n
  let g := physicalCompleteGraph n
  let G := t4ActualGood n a
  have hc := actual_gate_probability_complement (actualRankLaw T) (actualRankGate T H g G)
  have hp := actual_rank_gate_prob_eq_guarded_unit T H g (completeInitial_nodup n) G
  change prob (actualRankLaw T) (fun r=>!actualRankGate T H g G r)≤_ at he
  rw [t4_unit_prefix_equality] at hp
  linarith only [he,hc,hp]

theorem t4_actual_good_rows (n : ℕ) (hn : 12≤n) (a : ℝ) (i : ℕ) (G : Graph)
    (hy : t4ActualGood n a i G) :
    G.Nodup ∧ (G.toFinset.card:ℝ)=lowerCommonM₀ n-3*(i:ℝ) ∧ G.toFinset.Nonempty ∧
    ∃ Y : ℝ, (n:ℝ)^(2*sharedCutEta)≤Y ∧
      ∀ e∈G, (1-(n:ℝ)^(-a))*Y≤((trackingWedges (physicalCompleteOffers n) G e).card:ℝ) ∧
      ((trackingWedges (physicalCompleteOffers n) G e).card:ℝ)≤(1+(n:ℝ)^(-a))*Y := by
  obtain ⟨⟨hi,hG,hR⟩,_⟩ := hy.1
  obtain ⟨hND,hMass,hGeo⟩ := complete_accepted_geometry hG
  have hGeom := wheel_integerCut_corridor hn (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) i hi
  rw [←wheel_completeMass_choose,←lowerCommonM₀_matches_completeMass] at hGeom
  have hM : 0<lowerCommonM₀ n-3*(i:ℝ) :=
    (div_pos (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _) (by norm_num) : (0:ℝ)<(n:ℝ)^(3/2+sharedCutEta)/4).trans_le hGeom.1
  refine ⟨hND,hMass,Finset.card_pos.mp (by have hm' : (0:ℝ)<G.toFinset.card := hMass.symm ▸ hM; exact_mod_cast hm'),wheelCutDensity n (lowerCommonM₀ n) i,hGeom.2.2.1,?_⟩
  intro e he
  have hh := abs_le.mp (hR e (List.mem_toFinset.mpr he))
  rw [←incidence_eq_edgeHitChoices,incidence_live_eq_tracking] at hh
  exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩

theorem t4PrefixFloor_congr_before {A B : ℕ→ℝ} (H n i : ℕ)
    (hi : i+n≤H) (h : ∀ j<H,A j=B j) :
    t4PrefixFloor A n i = t4PrefixFloor B n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [t4PrefixFloor,t4PrefixFloor,h i (by omega),ih (i+1) (by omega)]

theorem t4_actual_guarded_seed_lower (n : ℕ) (hn : 12≤n) (a : ℝ)
    (F : Finset Edge) (hF : ∀ e∈F,e∈physicalCompleteGraph n)
    (hδ : (n:ℝ)^(-a)<1)
    (ρ : ℝ)
    (hPass : 1-ρ≤guardedSeedSurvival (physicalCompleteOffers n) ∅
      (t4ActualGood n a) (lowerCommonSteps n) 0 (physicalCompleteGraph n)) :
    let m₀ := lowerCommonM₀ n
    let H := lowerCommonSteps n
    let m := m₀-3*(H:ℝ)
    let p := m/m₀
    let δ := (n:ℝ)^(-a)
    let β := (F.card:ℝ)*((1+δ)/(1-δ))
    let b := 3*β/m
    b<1 →
    p^(β/(1-b))-ρ ≤ guardedSeedSurvival (physicalCompleteOffers n) F
      (t4ActualGood n a) H 0 (physicalCompleteGraph n) := by
  classical
  intro m₀ H m p δ β b hb
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hd0 : 0≤δ := by positivity
  have hβ : 0≤β := by dsimp [β]; exact mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith))
  have hGeom := wheel_integerCut_corridor hn (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) H le_rfl
  rw [←wheel_completeMass_choose,←lowerCommonM₀_matches_completeMass] at hGeom
  have hm : 0<m := (by positivity : (0:ℝ)<(n:ℝ)^(3/2+sharedCutEta)/4).trans_le hGeom.1
  let stay' (i : ℕ) := 1-3*β/(m₀-3*(i:ℝ))
  let stay (i : ℕ) := if i<H then stay' i else 0
  have hS (i : ℕ) : 0≤stay i ∧ stay i≤1 := by
    by_cases hi : i<H
    · have h1 : (i:ℝ)≤H := by exact_mod_cast hi.le
      have h2 : m≤m₀-3*(i:ℝ) := by dsimp [m]; linarith
      have h3 := (div_le_div_of_nonneg_left (by positivity : 0≤3*β) hm h2).trans hb.le
      have h4 : 0≤3*β/(m₀-3*(i:ℝ)) := div_nonneg (by positivity) (hm.le.trans h2)
      simp only [stay,ite_eq_left hi,stay']
      exact ⟨by linarith,by linarith⟩
    · simp [stay,hi]
  have hStep (i : ℕ) (G : Graph) (hG : t4ActualGood n a i G)
      (hF : ∀ e∈F,e∈G) (hA : (liveProposals (physicalCompleteOffers n) G).Nonempty) :
      stay i*((liveProposals (physicalCompleteOffers n) G).card:ℝ) ≤
        ((liveProposals (physicalCompleteOffers n) G).filter (fun t=>∀ e∈F,e∈removeOffer G t)).card := by
    by_cases hi : i<H
    · obtain ⟨_,hMass,hAlive,Y,hY,hRow⟩ := t4_actual_good_rows n hn a i G hG
      have hY0 := (Real.rpow_pos_of_pos hn0 _).trans_le hY
      have h := t4_step_seed_stay_lower _ F G hF hA hAlive Y δ hY0 hd0 hδ hRow
      rw [hMass] at h
      simpa only [stay,ite_eq_left hi,stay',β,mul_assoc] using h
    · simp [stay,hi]
  have h := t4_survival_lower_with_failed_gate (physicalCompleteOffers n) F (t4ActualGood n a) stay hS hStep
    H 0 (physicalCompleteGraph n) hF
  rw [t4PrefixFloor_congr_before H H 0 (by omega) (B:=stay') (fun j hj=>ite_eq_left hj)] at h
  have hBase := t4PrefixFloor_mass_ratio m₀ β b (β/(1-b)) H 0 (by simpa [m] using hm) hβ
    (by simp [b,m]) hb le_rfl
  simp only [Nat.zero_add,Nat.cast_zero,mul_zero,sub_zero] at hBase
  change p^(β/(1-b))≤t4PrefixFloor stay' H 0 at hBase
  linarith only [h,hBase,hPass]

set_option maxHeartbeats 1200000 in
theorem t4_eventually_cut_suffix_sandwich {a : ℝ} (ha : 0<a) (haη : a≤2*sharedCutEta) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : Graph), t4ActualGood n a (lowerCommonSteps n) G →
      ∀ (F : Finset Edge), F⊆G.toFinset → 2≤F.card →
      ∀ (v : ℕ) (labels : Fin v→ℕ),
      let U := Finset.univ.image labels
      (∀ e∈F,e.1∈U ∧ e.2∈U) →
      (∀ t : Offer,¬faceEdges t⊆F) →
      ∀ d : ℕ,0<d →
      let ε := 3*(n:ℝ)^(-a/4)
      let D := lowerCommonD n
      let B := ⌊2*D⌋₊
      (1-ε)^F.card*(benchmark D 1)^F.card-t4Risk F U labels d n B D G ≤
        t4SuffixProbability (physicalCompleteOffers n) F G ∧
      t4SuffixProbability (physicalCompleteOffers n) F G ≤
        (1+ε)^F.card*(benchmark D 1)^F.card+t4Risk F U labels d n B D G := by
  classical
  have ha' : a≤2*(1/10000000000:ℝ) := haη
  filter_upwards [t4_actual_cut_local_cavity ha ha',eventually_ge_atTop (12:ℕ)] with n hc hn
  intro G hG F hF hN v labels U hKnown hFree d hd ε D B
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
  obtain ⟨⟨_,hq,hRow⟩,_⟩ := hG.1
  obtain ⟨hND,hM,hGeo⟩ := complete_accepted_geometry hq
  have hPool (t : Offer) (ht : Eligible G t) : t∈os.toFinset := by
    have htT : t∈T := physicalCompleteStateOK_pool hq ht
    have hh : t∈liveProposals T G := Finset.mem_filter.mpr ⟨htT,ht⟩
    simpa [os,suffixCatalog] using hh
  have hSort (e : Edge) (he : e∈G.toFinset) : e.1<e.2 := (hGeo e (List.mem_toFinset.mp he)).1
  have hBound (e : Edge) (he : e∈G.toFinset) : e.2<n := (hGeo e (List.mem_toFinset.mp he)).2
  have hVert : ∀ t∈os,∀ x∈faceVerts t,x<n := by
    intro t ht x hX
    exact Finset.mem_range.mp ((mem_physicalCompleteOffers.mp (hIn t (List.mem_toFinset.mpr ht))) hX)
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
  have hC := hc G os hw hPool hSort hBound
    (by simpa only [←lowerCommonD_matches_wheelDensity] using! hRow') hW Root e d hd
  obtain ⟨hC, fuel,hF0,hD0,hSite,hPriv⟩ := hC
  have hDpos : 0<D := by
    have hh := wheel_integerCut_corridor hn (show 0≤sharedCutEta by norm_num [sharedCutEta])
      (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) (lowerCommonSteps n) le_rfl
    dsimp [D]
    rw [lowerCommonD_matches_wheelDensity,wheel_completeMass_choose]
    exact (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega) : (0:ℝ)<n) _).trans_le hh.2.2.1
  apply t4_host_suffix_sandwich T G F hF hN hND U labels rfl
    (fun e he=>hSort e (hF he)) hKnown hFree d n B D ε hDpos hVert hC fuel hF0 hD0 hSite
  have hCard : Fintype.card Root=F.card := Fintype.card_coe F
  have hDC : wheelCutDensity n (n.choose 2:ℝ) (actualCut (1/10000000000:ℝ) n)=D := by
    dsimp [D]
    rw [lowerCommonD_matches_wheelDensity,wheel_completeMass_choose]
    rfl
  dsimp only at hPriv
  rw [hCard,hDC] at hPriv
  exact hPriv

noncomputable def t4OriginalPositive (n : ℕ) (F : Finset Edge) : ℝ :=
  prob (actualRankLaw (physicalCompleteOffers n))
    (fun r=>t4SeedHit F (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r))

set_option maxHeartbeats 1500000 in
theorem t4_original_positive_quantitative {a : ℝ} (ha0 : 0<a) (ha : a<canonicalBFLGamma)
    (q : ℝ) (hq : 0≤q) :
    ∀ᶠ n : ℕ in atTop,
      let x := (n:ℝ)
      let H := lowerCommonSteps n
      let m₀ := lowerCommonM₀ n
      let m := m₀-3*(H:ℝ)
      let p := m/m₀
      let D := lowerCommonD n
      let Q := benchmark D 1
      let d := t4Depth q n
      let δ := x^(-a)
      let ε := 3*x^(-a/4)
      let ρ := 5*x^(-q)
      let Y := x^(2*sharedCutEta)
      ∀ (F : Finset Edge),2≤F.card →
      (∀ e∈F,e∈physicalCompleteGraph n) →
      (∀ t : Offer,¬faceEdges t⊆F) →
      ∀ (v : ℕ) (labels : Fin v→ℕ), let U := Finset.univ.image labels
      (∀ e∈F,e.1∈U ∧ e.2∈U) →
      let k := F.card
      let β := (k:ℝ)*((1+δ)/(1-δ))
      let b := 3*β/m
      let cap := k+6*d+1
      let S := uniformSpreadMultiplier cap H Y δ m₀
      let C := ((U.card:ℝ)^2 + (((16:ℝ)*((v:ℝ)+4))/((3:ℝ)/4)^2)*(scale D)^27)
      let R := (k:ℝ)^2*(x^(-q)*S*p^k+S*p^(k+1)*C)
      spreadLoss cap Y δ≤1 → b<1 →
      (1-ε)^k*Q^k*(p^(β/(1-b))-ρ)-R ≤ t4OriginalPositive n F ∧
      t4OriginalPositive n F≤(1+ε)^k*Q^k*(S*p^k)+R+ρ := by
  classical
  have haη : a≤2*sharedCutEta := ha.le.trans (by norm_num [canonicalBFLGamma,canonicalBFLM,sharedCutEta])
  have hr := ((tendsto_rpow_neg_atTop (show 0<a/4 by positivity)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (Iio_mem_nhds (show (0:ℝ)<1/4 by norm_num))
  have hδ := ((tendsto_rpow_neg_atTop ha0).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [t4_actual_good_pass ha0 ha q hq,t4_eventually_cut_suffix_sandwich ha0 haη,
    hr,hδ,eventually_ge_atTop (12:ℕ)] with n hPass hLocal hrN hδN hn
  intro x H m₀ m p D Q d δ ε ρ Y F hF2 hFstart hFree v labels U hKnow k β b cap S C R hLoss hb
  let T := physicalCompleteOffers n
  let G := physicalCompleteGraph n
  let good := t4ActualGood n a
  have hx : 0<x := by dsimp [x]; exact_mod_cast (show 0<n by omega)
  have hCorr := wheel_integerCut_corridor hn (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) H le_rfl
  rw [←wheel_completeMass_choose,←lowerCommonM₀_matches_completeMass] at hCorr
  have hm : 0<m := (div_pos (Real.rpow_pos_of_pos hx _) (by norm_num)).trans_le hCorr.1
  have hY0 : 0<Y := Real.rpow_pos_of_pos hx _
  have hDc : D=wheelCutDensity n m₀ H := by
    dsimp [D,m₀,H]
    rw [lowerCommonD_matches_wheelDensity,←lowerCommonM₀_matches_completeMass]
  have hD0 : 0<D := by rw [hDc]; exact hY0.trans_le hCorr.2.2.1
  have hDhi : D≤x := hDc.symm ▸ hCorr.2.2.2
  have hDcal : D=x*p^2 := by rw [hDc]; rfl
  have hp : 0≤p := by
    dsimp [p]
    exact div_nonneg hm.le (hm.le.trans hCorr.2.1)
  have hδ0 : 0≤δ := by positivity
  have hε1 : ε≤1 := by
    have hr : x^(-a/4)<1/4 := by
      change (n:ℝ)^(-(a/4)) < (1:ℝ)/4 at hrN
      simpa only [neg_div] using hrN
    change 3*x^(-a/4)≤1
    linarith
  have hS0 : 0≤S := Real.exp_nonneg _
  have hSpread := uniform_spread_from_tracking T good G cap H m₀ Y δ hm hY0 hδ0 hLoss
    (fun i Z hZ=>t4_actual_good_rows n hn a i Z hZ)
  have hLow := t4_actual_guarded_seed_lower n hn a F hFstart hδN ρ hPass hb
  have hHigh := hSpread F (by dsimp [cap,k]; omega)
  have hTail := t4_depth_collision_tail q hq (by omega : 3≤n) hD0 hDhi
    (Nat.floor_le (by positivity : 0≤2*D))
  let B : ℕ := ⌊2*D⌋₊
  have hBudget := t4_risk_prefix_bound T good H G F U labels d n B D p S hD0 hp hS0 hDcal hSpread
  have hBudget' : prefixValue T good (t4Risk F U labels d n B D) H 0 G≤R := by
    refine hBudget.trans ?_
    dsimp only [R]
    have hTail' : 2*(((scale D)^3/((3:ℝ)/4)^2)*coeff (4*(B:ℝ)*timeBudget D) d) ≤ x^(-q) := by
      rw [←mul_assoc]
      exact hTail
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hTail' hS0) (pow_nonneg hp k)
    exact mul_le_mul_of_nonneg_left (add_le_add_left hh _) (by positivity)
  have hLocal' (Z : Graph) (hZ : good H Z) (hFZ : F⊆Z.toFinset) :=
    hLocal Z hZ F hFZ hF2 v labels hKnow hFree d (t4Depth_pos q hq (by omega))
  have hM := t4_prefix_probability_sandwich T good H G F U labels d n B D ε hLocal'
  have hMix := mixed_terminal_probability_eq_one_rank T H G (completeInitial_nodup n) (t4SeedHit F)
    (Fintype.equivFin (OfferType T.toList)).symm
  change _=t4OriginalPositive n F at hMix
  dsimp only at hM
  rw [hMix] at hM
  have hLo := mul_le_mul_of_nonneg_left hLow
      (show 0≤(1-ε)^k*Q^k from mul_nonneg (pow_nonneg (sub_nonneg.mpr hε1) _)
        (pow_nonneg (benchmark_pos hD0.le (by norm_num)).le _))
  have hHi := mul_le_mul_of_nonneg_left hHigh
      (show 0≤(1+ε)^k*Q^k from mul_nonneg (pow_nonneg (by positivity) _)
        (pow_nonneg (benchmark_pos hD0.le (by norm_num)).le _))
  change (1-ε)^k*Q^k*(p^(β/(1-b))-ρ)≤ (1-ε)^k*Q^k*guardedSeedSurvival T F good H 0 G at hLo
  change (1+ε)^k*Q^k*guardedSeedSurvival T F good H 0 G≤(1+ε)^k*Q^k*(S*p^k) at hHi
  change 1-ρ≤guardedSeedSurvival T ∅ good H 0 G at hPass
  exact ⟨by linarith only [hM.1,hLo,hBudget'],by linarith only [hM.2,hHi,hBudget',hPass]⟩

end
end JSP960.BookPrivateCavity.SameM


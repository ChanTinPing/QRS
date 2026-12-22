module

public import TerminalDegreeLateEnergyPortableBFLNumerics
public import BookPrivateCavityBFLActualSideFamily
@[expose] public section
namespace JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM
open JSP960.BookSingleSurvival.IntegerCut
open Filter Real Asymptotics JSP960.RemovalTerminalLaw JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Topology

set_option maxHeartbeats 1700000 in
theorem eventually_portableBFL_sideChart_before_strips {j : ℕ} (F : ForwardSideFan j)
    (t : LadderState) (ht : LadderGood t) (I : Finset ℕ) (hI : F.RootCompatible I)
    (h0 : 0∈I) (h1 : 1∈I)
    (hCov : I ∪ (Finset.univ : Finset (Fin (j+1))).image F.label = Finset.range (t.last+1))
    (hEdges : forwardCoreTests t I=F.edges)
    (M : ℕ) (hM : 3≤M) (hSz : j+1=M-1)
    {cutoff : ℝ} (hc : 0≤cutoff) (hc1 : cutoff≤1/2) (hMcut : 1/(M:ℝ)≤cutoff) {γ γ' η : ℝ}
    (hΓ : γ'<γ) (hη : 0<η) (hEg : η<γ') (hEm : η<1/(2*(M:ℝ))) (q : ℝ) (hq : 0≤q) :
    ∀ᶠ N : ℕ in atTop,
      let s := physicalCompleteTrackingState N
      let T := physicalCompleteOffers N
      let H := actualCut cutoff N
      let p := sharedBFLp N
      let Scale (z : TrackingState) := (N:ℝ)^(j+1)*(p z.index)^F.edges.card
      trackingHit T ∅ (fun z => ¬portableBFLBeforeStrips cutoff N M γ z.index z.graph)
        (fun z => ∃ r : ℕ→Fin N, Set.InjOn r I ∧ z.index≤H ∧
          (N:ℝ)^(-η)*Scale z≤|((fullSideLadderRoster t ht I r z.graph).card:ℝ)-Scale z|)
        H s ≤ (N:ℝ)^(-q) := by
  let q' := q+(I.card:ℝ)
  have hq' : 0≤q'+2 := by dsimp [q']; positivity
  have HC := eventually_side_forward_real F I hI M hM hSz hη hEg hEm hq'
  have HRow := eventually_portableBFL_uniform_rows M hM hc hc1 hMcut hΓ
  have HThin := eventually_side_thin_numerics M F.edges.card hM (show 0<γ' by linarith)
  filter_upwards [HC,HRow,HThin,eventually_ge_atTop (max 12 (j+1))] with
    N HCN hRowN HThinN hN
  dsimp only
  let x : ℝ := N
  let s := physicalCompleteTrackingState N
  let T := physicalCompleteOffers N
  let H := actualCut cutoff N
  let p := sharedBFLp N
  let m₀ := (N.choose 2:ℝ)
  let δ := x^(-γ')
  let good := portableBFLBeforeStrips cutoff N M γ
  let stop (z : TrackingState) : Prop := ¬good z.index z.graph
  let Scale (z : TrackingState) := x^(j+1)*(p z.index)^F.edges.card
  let P (r : ℕ→Fin N) (z : TrackingState) := z.index≤H ∧ x^(-η)*Scale z≤
    |((fullSideLadderRoster t ht I r z.graph).card:ℝ)-Scale z|
  have hN12 : 12≤N := (le_max_left ..).trans hN
  have hN1 : 1≤N := by omega
  have hx : 0<x := by
    change (0:ℝ)<(N:ℝ)
    exact_mod_cast (show 0<N by omega)
  have hxJ : ((j+1:ℕ):ℝ)≤x := by
    change ((j+1:ℕ):ℝ)≤(N:ℝ)
    exact_mod_cast (show j+1≤N from (le_max_right ..).trans hN)
  obtain ⟨hH,hLo,_,hp,_,_⟩ := portableBFL_cutoff_numerics hN12 hc hc1 hMcut
  have hThin := HThinN m₀ δ H hLo (Real.rpow_nonneg hx.le _) le_rfl hp
  dsimp only at hThin
  obtain ⟨hm,hSix,hmN,hK,hD,hδcap,hδlog,hlog⟩ := hThin
  have hG := fun i G hg => hRowN i G hg
  have hExt : ∀ r r' : ℕ→Fin N, (∀ i∈I,r i=r' i) → ∀ z, P r z→P r' z := by
    intro r r' he z hz
    simpa only [P,←full_side_roster_root_congr t ht I h0 h1 r r' he z.graph] using hz
  refine trackingHit_side_root_union I ⟨0,by omega⟩ T stop P H s q hExt ?_
  intro r hr
  have hComplete : ∀ e : Edge,e.1<e.2 → e.2<N → e∈s.graph := by
    intro e h1 h2
    exact Finset.mem_toList.mpr (mem_physicalCompleteEdges.mpr ⟨h1,h2⟩)
  have hC := HCN r hr T good H s m₀ δ ((N:ℝ)/m₀^2) rfl hComplete
    hm hSix hmN hK hD (Real.rpow_nonneg hx.le _) hδcap le_rfl hδlog hlog hp (by
      intro i G hg
      obtain ⟨hNo,hMass,hNon,hLbl,hR⟩ := hG i G hg
      exact ⟨hNo,hMass,hNon,fun e he => (hLbl e he).1,hR⟩)
  refine (trackingHit_mono T ∅ stop _ _ (fun z hz => ?_) H s).trans (hC.trans ?_)
  · obtain ⟨hi,hz⟩ := hz
    refine ⟨hi,?_⟩
    have hScale : sidePhysicalScale N j F.edges.card m₀ H z.index=Scale z := by
      simp only [Scale,sidePhysicalScale,min_eq_left hi,p,sharedBFLp,bflNoiseDensity,m₀,x]
    rw [hScale,sideFull_roster_ladder_count F t ht I hI h0 h1 hCov hEdges]
    have hp0 : 0<p z.index := (Real.rpow_pos_of_pos hx _).trans_le
      (portableBFL_density_ceil hN12 hi hc hc1 hMcut)
    have hPos : 0<Scale z := mul_pos (pow_pos hx _) (pow_pos hp0 _)
    have hA : |((fullSideLadderRoster t ht I r z.graph).card:ℝ)-Scale z| =
        Scale z*|((fullSideLadderRoster t ht I r z.graph).card:ℝ)/Scale z-1| := by
      have he : ((fullSideLadderRoster t ht I r z.graph).card:ℝ)-Scale z =
          Scale z*(((fullSideLadderRoster t ht I r z.graph).card:ℝ)/Scale z-1) := by
        field_simp [hPos.ne']
      rw [he,abs_mul,abs_of_pos hPos]
    rw [hA,mul_comm (x^(-η)) (Scale z)] at hz
    exact (mul_le_mul_iff_right₀ hPos).mp hz
  · have hH' : ((H:ℝ)+1)≤x^2 := by
      change ((H:ℝ)+1)≤(N:ℝ)^2
      exact_mod_cast hH
    have hB : ((H:ℝ)+1)*((j+1:ℕ):ℝ)*x ≤ x^4 := by
      have hA := mul_le_mul hH' hxJ (by positivity) (sq_nonneg x)
      have h := mul_le_mul_of_nonneg_right hA hx.le
      exact h
    have h2 : (2:ℝ)≤x := by
      change (2:ℝ)≤(N:ℝ)
      exact_mod_cast (show 2≤N by omega)
    have hE : x^4*x^(-(q'+2)-4)=x^(-q'-2) := by
      rw [←Real.rpow_natCast,←Real.rpow_add hx]
      congr 1
      push_cast
      ring
    change x^(-(q'+2)-1)+((H:ℝ)+1)*((j+1:ℕ):ℝ)*x*x^(-(q'+2)-4)≤x^(-q')
    refine (add_le_add_right (mul_le_mul_of_nonneg_right hB (by positivity)) _).trans ?_
    rw [hE,show -(q'+2)-1= -q'-2-1 by ring]
    have hExp : x^(-q'-2-1)≤x^(-q'-2) := Real.rpow_le_rpow_of_exponent_le
        (show 1≤x by linarith) (by linarith)
    refine (add_le_add_left hExp _).trans ?_
    rw [show -q'-2= -q'+ -2 by ring,Real.rpow_add hx,←two_mul,
      show 2*(x^(-q')*x^(-2:ℝ))=(2*x^(-2:ℝ))*x^(-q') by ring]
    refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans_eq (one_mul _)
    rw [Real.rpow_neg hx.le,Real.rpow_two,←div_eq_mul_inv]
    exact (div_le_one (sq_pos_of_pos hx)).mpr (by nlinarith only [h2,sq_nonneg (x-1)])

noncomputable def portableBFLRegularSideBad (cutoff : ℝ) (M N : ℕ) (η : ℝ) (p : List LadderLetter)
    (z : TrackingState) : Prop :=
  ∃ (s t : LadderState) (b : ℕ) (hp : ladderRun emptyLadder p=some s) (hpn : p≠[])
    (hb : b<s.last-1), s.other=some b ∧
      ∃ ht : ladderRun s (.one::List.replicate (M-2) .zero)=some t,
        let hs := (ladderRun_good_count _ _ _ (show LadderGood emptyLadder by simp [emptyLadder,LadderGood]) hp).1
        let hT := (ladderRun_good_count _ _ _ hs ht).1
        let hL : 2≤s.last := by
          have h := (ladder_count_exponents s p hp).1
          have := List.length_pos_iff.mpr hpn
          omega
        let F := regularForwardSideFan s.last b (M-2) hL hb
        let I := regularRoleRoots (s.last-1) (M-2)
        let ref := (N:ℝ)^(M-2+1)*(sharedBFLp N z.index)^F.edges.card
        ∃ r : ℕ→Fin N, Set.InjOn r I ∧ z.index≤actualCut cutoff N ∧
          (N:ℝ)^(-η)*ref≤|((fullSideLadderRoster t hT I r z.graph).card:ℝ)-ref|

noncomputable def portableBFLExceptionalSideBad (cutoff : ℝ) (M N : ℕ) (η : ℝ) (p : List LadderLetter)
    (z : TrackingState) : Prop :=
  ∃ (s t : LadderState) (hp : ladderRun emptyLadder p=some s)
      (ht : ladderRun s (.escape::.one::.one::.one::List.replicate (M-3) .zero)=some t),
        let hs := (ladderRun_good_count _ _ _ (show LadderGood emptyLadder by simp [emptyLadder,LadderGood]) hp).1
        let hT := (ladderRun_good_count _ _ _ hs ht).1
        let F := exceptionalForwardSideFan s.last (M-3)
        let I := exceptionalRoleRoots s.last (M-3)
        let ref := (N:ℝ)^(M-3+2)*(sharedBFLp N z.index)^F.edges.card
        ∃ r : ℕ→Fin N, Set.InjOn r I ∧ z.index≤actualCut cutoff N ∧
          (N:ℝ)^(-η)*ref≤|((fullSideLadderRoster t hT I r z.graph).card:ℝ)-ref|

noncomputable def portableBFLSideBad (cutoff : ℝ) (M N : ℕ) (η : ℝ) (z : TrackingState) : Prop :=
  ∃ p∈bflWordBall (3*M-1),
    portableBFLRegularSideBad cutoff M N η p z ∨ portableBFLExceptionalSideBad cutoff M N η p z

private theorem trackImpossible (T : Finset Offer) (stop P : TrackingState→Prop)
    (n : ℕ) (s : TrackingState) (hZ : ∀ z,¬P z) :
    trackingHit T ∅ stop P n s=0 :=
  trackingHit_future_impossible T ∅ stop P 0 (fun z hz => (hZ z hz).elim) n s
    (Nat.zero_le _) (hZ _)

set_option maxHeartbeats 1500000 in
theorem eventually_portableBFL_regularSide_before_strips (p : List LadderLetter)
    (M : ℕ) (hM : 3≤M) {cutoff : ℝ} (hc : 0≤cutoff) (hc1 : cutoff≤1/2) (hMcut : 1/(M:ℝ)≤cutoff) {γ γ' η : ℝ}
    (hΓ : γ'<γ) (hη : 0<η) (hEg : η<γ') (hEm : η<1/(2*(M:ℝ))) (q : ℝ) (hq : 0≤q) :
    ∀ᶠ N : ℕ in atTop,
      trackingHit (physicalCompleteOffers N) ∅ (fun z => ¬portableBFLBeforeStrips cutoff N M γ z.index z.graph)
        (portableBFLRegularSideBad cutoff M N η p) (actualCut cutoff N) (physicalCompleteTrackingState N) ≤ (N:ℝ)^(-q) := by
  classical
  by_cases HC : ∃ (s t : LadderState) (b : ℕ), ladderRun emptyLadder p=some s ∧ p≠[] ∧
      b<s.last-1 ∧ s.other=some b ∧ ladderRun s (.one::List.replicate (M-2) .zero)=some t
  · obtain ⟨s,t,b,hp,hpn,hb,hO,ht⟩ := HC
    have hs := (ladderRun_good_count _ _ _ (show LadderGood emptyLadder by simp [emptyLadder,LadderGood]) hp).1
    have hT := (ladderRun_good_count _ _ _ hs ht).1
    have hL : 2≤s.last := by
      have h := (ladder_count_exponents s p hp).1
      have := List.length_pos_iff.mpr hpn
      omega
    let F := regularForwardSideFan s.last b (M-2) hL hb
    let I := regularRoleRoots (s.last-1) (M-2)
    obtain ⟨h0,h1,hI,hEdges,hCov⟩ := bflRole_regular_pinned_chart p s t (M-2) b hp hpn hb hO ht
    have H := eventually_portableBFL_sideChart_before_strips F t hT I hI h0 h1 hCov hEdges
      M hM (by omega) hc hc1 hMcut hΓ hη hEg hEm q hq
    filter_upwards [H] with N HN
    refine (trackingHit_mono _ ∅ _ _ _ ?_ _ _).trans HN
    rintro z ⟨s',t',b',hp',_,_,hO',ht',r,hr,hi,hd⟩
    have heS : s'=s := Option.some.inj (hp'.symm.trans hp)
    subst s'
    have heB : b'=b := Option.some.inj (hO'.symm.trans hO)
    subst b'
    have heT : t'=t := Option.some.inj (ht'.symm.trans ht)
    subst t'
    exact ⟨r,hr,hi,hd⟩
  · filter_upwards with N
    rw [trackImpossible _ _ _ _ _ (fun _ ⟨s,t,b,hp,hpn,hb,hO,ht,_⟩ => HC ⟨s,t,b,hp,hpn,hb,hO,ht⟩)]
    positivity

set_option maxHeartbeats 1500000 in
theorem eventually_portableBFL_exceptionalSide_before_strips (p : List LadderLetter)
    (M : ℕ) (hM : 3≤M) {cutoff : ℝ} (hc : 0≤cutoff) (hc1 : cutoff≤1/2) (hMcut : 1/(M:ℝ)≤cutoff) {γ γ' η : ℝ}
    (hΓ : γ'<γ) (hη : 0<η) (hEg : η<γ') (hEm : η<1/(2*(M:ℝ))) (q : ℝ) (hq : 0≤q) :
    ∀ᶠ N : ℕ in atTop,
      trackingHit (physicalCompleteOffers N) ∅ (fun z => ¬portableBFLBeforeStrips cutoff N M γ z.index z.graph)
        (portableBFLExceptionalSideBad cutoff M N η p) (actualCut cutoff N) (physicalCompleteTrackingState N) ≤ (N:ℝ)^(-q) := by
  classical
  by_cases HC : ∃ (s t : LadderState), ladderRun emptyLadder p=some s ∧
      ladderRun s (.escape::.one::.one::.one::List.replicate (M-3) .zero)=some t
  · obtain ⟨s,t,hp,ht⟩ := HC
    have hs := (ladderRun_good_count _ _ _ (show LadderGood emptyLadder by simp [emptyLadder,LadderGood]) hp).1
    have hT := (ladderRun_good_count _ _ _ hs ht).1
    let F := exceptionalForwardSideFan s.last (M-3)
    let I := exceptionalRoleRoots s.last (M-3)
    obtain ⟨h0,h1,hI,hEdges,hCov⟩ := bflRole_exceptional_pinned_chart s t (M-3) hs ht
    have H := eventually_portableBFL_sideChart_before_strips F t hT I hI h0 h1 hCov hEdges
      M hM (by omega) hc hc1 hMcut hΓ hη hEg hEm q hq
    filter_upwards [H] with N HN
    refine (trackingHit_mono _ ∅ _ _ _ ?_ _ _).trans HN
    rintro z ⟨s',t',hp',ht',r,hr,hi,hd⟩
    have heS : s'=s := Option.some.inj (hp'.symm.trans hp)
    subst s'
    have heT : t'=t := Option.some.inj (ht'.symm.trans ht)
    subst t'
    exact ⟨r,hr,hi,hd⟩
  · filter_upwards with N
    rw [trackImpossible _ _ _ _ _ (fun _ ⟨s,t,hp,ht,_⟩ => HC ⟨s,t,hp,ht⟩)]
    positivity


set_option maxHeartbeats 1400000 in
theorem eventually_portableBFL_sideFamily_before_strips
    (M : ℕ) (hM : 3≤M) {cutoff : ℝ} (hc : 0≤cutoff) (hc1 : cutoff≤1/2) (hMcut : 1/(M:ℝ)≤cutoff) {γ γ' η : ℝ}
    (hΓ : γ'<γ) (hη : 0<η) (hEg : η<γ') (hEm : η<1/(2*(M:ℝ))) (q : ℝ) (hq : 0≤q) :
    ∀ᶠ N : ℕ in atTop,
      trackingHit (physicalCompleteOffers N) ∅ (fun z => ¬portableBFLBeforeStrips cutoff N M γ z.index z.graph)
        (portableBFLSideBad cutoff M N η) (actualCut cutoff N) (physicalCompleteTrackingState N) ≤ (N:ℝ)^(-q) := by
  let J := bflWordBall (3*M-1)
  let P (p : List LadderLetter) (N : ℕ) (z : TrackingState) :=
    portableBFLRegularSideBad cutoff M N η p z ∨ portableBFLExceptionalSideBad cutoff M N η p z
  let R (p : List LadderLetter) (N : ℕ) :=
    trackingHit (physicalCompleteOffers N) ∅ (fun z => ¬portableBFLBeforeStrips cutoff N M γ z.index z.graph)
      (P p N) (actualCut cutoff N) (physicalCompleteTrackingState N)
  have H (p : List LadderLetter) : ∀ᶠ N : ℕ in atTop, R p N≤2*(N:ℝ)^(-(q+1)) := by
    have A := eventually_portableBFL_regularSide_before_strips p M hM hc hc1 hMcut hΓ hη hEg hEm (q+1)
      (by positivity)
    have B := eventually_portableBFL_exceptionalSide_before_strips p M hM hc hc1 hMcut hΓ hη hEg hEm (q+1)
      (by positivity)
    filter_upwards [A,B] with N hA hB
    exact (trackingHit_or _ ∅ _ _ _ _ _).trans ((add_le_add hA hB).trans_eq (by ring))
  have HH := (eventually_all_finset J (p:=fun p N => R p N≤2*(N:ℝ)^(-(q+1)))).mpr
    (fun p _ => H p)
  filter_upwards [HH,eventually_ge_atTop (max 1 (2*J.card))] with N hHN hN
  have hx : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  unfold portableBFLSideBad
  refine (trackingHit_union J _ ∅ _ (fun p z => P p N z) _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ J,2*(N:ℝ)^(-(q+1)) := Finset.sum_le_sum hHN
    _ = (2*(J.card:ℝ))*(N:ℝ)^(-(q+1)) := by simp; ring
    _ ≤ (N:ℝ)*(N:ℝ)^(-(q+1)) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 2*J.card≤N from (le_max_right ..).trans hN)) (by positivity)
    _ = _ := by
      nth_rw 1 [←Real.rpow_one (N:ℝ)]
      rw [← Real.rpow_add hx]
      congr 1; ring

theorem portableBFL_regularSide_box {cutoff : ℝ} {M N : ℕ} {η : ℝ} (z : TrackingState)
    (p : List LadderLetter) (s t : LadderState) (b : ℕ)
    (hprefix : p.length≤3*M-1) (hp : ladderRun emptyLadder p=some s) (hpn : p≠[])
    (hb : b<s.last-1) (hO : s.other=some b)
    (ht : ladderRun s (.one::List.replicate (M-2) .zero)=some t)
    (htG : LadderGood t) (r : ℕ→Fin N) (hr : Set.InjOn r (regularRoleRoots (s.last-1) (M-2)))
    (hi : z.index≤actualCut cutoff N) (hGood : ¬portableBFLSideBad cutoff M N η z) :
    let hL : 2≤s.last := by
      have h := (ladder_count_exponents s p hp).1
      have := List.length_pos_iff.mpr hpn
      omega
    let F := regularForwardSideFan s.last b (M-2) hL hb
    let ref := (N:ℝ)^(M-2+1)*(sharedBFLp N z.index)^F.edges.card
    |((fullSideLadderRoster t htG (regularRoleRoots (s.last-1) (M-2)) r z.graph).card:ℝ)-ref| <
      (N:ℝ)^(-η)*ref := by
  dsimp only
  apply lt_of_not_ge
  intro h
  exact hGood ⟨p,(mem_bflWordBall _ _).mpr hprefix,Or.inl ⟨s,t,b,hp,hpn,hb,hO,ht,r,hr,hi,h⟩⟩

theorem portableBFL_exceptionalSide_box {cutoff : ℝ} {M N : ℕ} {η : ℝ} (z : TrackingState)
    (p : List LadderLetter) (s t : LadderState)
    (hprefix : p.length≤3*M-1) (hp : ladderRun emptyLadder p=some s)
    (ht : ladderRun s (.escape::.one::.one::.one::List.replicate (M-3) .zero)=some t)
    (htG : LadderGood t) (r : ℕ→Fin N) (hr : Set.InjOn r (exceptionalRoleRoots s.last (M-3)))
    (hi : z.index≤actualCut cutoff N) (hGood : ¬portableBFLSideBad cutoff M N η z) :
    let F := exceptionalForwardSideFan s.last (M-3)
    let ref := (N:ℝ)^(M-3+2)*(sharedBFLp N z.index)^F.edges.card
    |((fullSideLadderRoster t htG (exceptionalRoleRoots s.last (M-3)) r z.graph).card:ℝ)-ref| <
      (N:ℝ)^(-η)*ref := by
  dsimp only
  apply lt_of_not_ge
  intro h
  exact hGood ⟨p,(mem_bflWordBall _ _).mpr hprefix,Or.inr ⟨s,t,hp,ht,r,hr,hi,h⟩⟩

#print axioms eventually_portableBFL_sideFamily_before_strips
end JSP960.BookPrivateCavity

module

public import BookPrivateCavityBFLActualSideChart
public import RemovalTerminalLawEarlyTrackingBFLRoleSidePinnedChart
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Real Asymptotics JSP960.RemovalTerminalLaw JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Topology BigOperators

noncomputable def sharedBFLRegularSideBad (M N : ℕ) (η : ℝ) (p : List LadderLetter)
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
        ∃ r : ℕ→Fin N, Set.InjOn r I ∧ z.index≤sharedBFLH N ∧
          (N:ℝ)^(-η)*ref≤|((fullSideLadderRoster t hT I r z.graph).card:ℝ)-ref|

noncomputable def sharedBFLExceptionalSideBad (M N : ℕ) (η : ℝ) (p : List LadderLetter)
    (z : TrackingState) : Prop :=
  ∃ (s t : LadderState) (hp : ladderRun emptyLadder p=some s)
      (ht : ladderRun s (.escape::.one::.one::.one::List.replicate (M-3) .zero)=some t),
        let hs := (ladderRun_good_count _ _ _ (show LadderGood emptyLadder by simp [emptyLadder,LadderGood]) hp).1
        let hT := (ladderRun_good_count _ _ _ hs ht).1
        let F := exceptionalForwardSideFan s.last (M-3)
        let I := exceptionalRoleRoots s.last (M-3)
        let ref := (N:ℝ)^(M-3+2)*(sharedBFLp N z.index)^F.edges.card
        ∃ r : ℕ→Fin N, Set.InjOn r I ∧ z.index≤sharedBFLH N ∧
          (N:ℝ)^(-η)*ref≤|((fullSideLadderRoster t hT I r z.graph).card:ℝ)-ref|

noncomputable def sharedBFLSideBad (M N : ℕ) (η : ℝ) (z : TrackingState) : Prop :=
  ∃ p∈bflWordBall (3*M-1),
    sharedBFLRegularSideBad M N η p z ∨ sharedBFLExceptionalSideBad M N η p z

private theorem trackImpossible (T : Finset Offer) (stop P : TrackingState→Prop)
    (n : ℕ) (s : TrackingState) (hZ : ∀ z,¬P z) :
    trackingHit T ∅ stop P n s=0 :=
  trackingHit_future_impossible T ∅ stop P 0 (fun z hz => (hZ z hz).elim) n s
    (Nat.zero_le _) (hZ _)

set_option maxHeartbeats 1500000 in
theorem eventually_sharedBFL_regularSide_before_strips (p : List LadderLetter)
    (M : ℕ) (hM : 3≤M) (hMcut : 1/(M:ℝ)≤1/10000000000) {γ γ' η : ℝ}
    (hΓ : γ'<γ) (hη : 0<η) (hEg : η<γ') (hEm : η<1/(2*(M:ℝ))) (q : ℝ) (hq : 0≤q) :
    ∀ᶠ N : ℕ in atTop,
      trackingHit (physicalCompleteOffers N) ∅ (fun z => ¬sharedBFLBeforeStrips N M γ z.index z.graph)
        (sharedBFLRegularSideBad M N η p) (sharedBFLH N) (physicalCompleteTrackingState N) ≤ (N:ℝ)^(-q) := by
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
    have H := eventually_sharedBFL_sideChart_before_strips F t hT I hI h0 h1 hCov hEdges
      M hM (by omega) hMcut hΓ hη hEg hEm q hq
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
theorem eventually_sharedBFL_exceptionalSide_before_strips (p : List LadderLetter)
    (M : ℕ) (hM : 3≤M) (hMcut : 1/(M:ℝ)≤1/10000000000) {γ γ' η : ℝ}
    (hΓ : γ'<γ) (hη : 0<η) (hEg : η<γ') (hEm : η<1/(2*(M:ℝ))) (q : ℝ) (hq : 0≤q) :
    ∀ᶠ N : ℕ in atTop,
      trackingHit (physicalCompleteOffers N) ∅ (fun z => ¬sharedBFLBeforeStrips N M γ z.index z.graph)
        (sharedBFLExceptionalSideBad M N η p) (sharedBFLH N) (physicalCompleteTrackingState N) ≤ (N:ℝ)^(-q) := by
  classical
  by_cases HC : ∃ (s t : LadderState), ladderRun emptyLadder p=some s ∧
      ladderRun s (.escape::.one::.one::.one::List.replicate (M-3) .zero)=some t
  · obtain ⟨s,t,hp,ht⟩ := HC
    have hs := (ladderRun_good_count _ _ _ (show LadderGood emptyLadder by simp [emptyLadder,LadderGood]) hp).1
    have hT := (ladderRun_good_count _ _ _ hs ht).1
    let F := exceptionalForwardSideFan s.last (M-3)
    let I := exceptionalRoleRoots s.last (M-3)
    obtain ⟨h0,h1,hI,hEdges,hCov⟩ := bflRole_exceptional_pinned_chart s t (M-3) hs ht
    have H := eventually_sharedBFL_sideChart_before_strips F t hT I hI h0 h1 hCov hEdges
      M hM (by omega) hMcut hΓ hη hEg hEm q hq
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
theorem eventually_sharedBFL_sideFamily_before_strips
    (M : ℕ) (hM : 3≤M) (hMcut : 1/(M:ℝ)≤1/10000000000) {γ γ' η : ℝ}
    (hΓ : γ'<γ) (hη : 0<η) (hEg : η<γ') (hEm : η<1/(2*(M:ℝ))) (q : ℝ) (hq : 0≤q) :
    ∀ᶠ N : ℕ in atTop,
      trackingHit (physicalCompleteOffers N) ∅ (fun z => ¬sharedBFLBeforeStrips N M γ z.index z.graph)
        (sharedBFLSideBad M N η) (sharedBFLH N) (physicalCompleteTrackingState N) ≤ (N:ℝ)^(-q) := by
  let J := bflWordBall (3*M-1)
  let P (p : List LadderLetter) (N : ℕ) (z : TrackingState) :=
    sharedBFLRegularSideBad M N η p z ∨ sharedBFLExceptionalSideBad M N η p z
  let R (p : List LadderLetter) (N : ℕ) :=
    trackingHit (physicalCompleteOffers N) ∅ (fun z => ¬sharedBFLBeforeStrips N M γ z.index z.graph)
      (P p N) (sharedBFLH N) (physicalCompleteTrackingState N)
  have H (p : List LadderLetter) : ∀ᶠ N : ℕ in atTop, R p N≤2*(N:ℝ)^(-(q+1)) := by
    have A := eventually_sharedBFL_regularSide_before_strips p M hM hMcut hΓ hη hEg hEm (q+1)
      (by positivity)
    have B := eventually_sharedBFL_exceptionalSide_before_strips p M hM hMcut hΓ hη hEg hEm (q+1)
      (by positivity)
    filter_upwards [A,B] with N hA hB
    exact (trackingHit_or _ ∅ _ _ _ _ _).trans ((add_le_add hA hB).trans_eq (by ring))
  have HH := (eventually_all_finset J (p:=fun p N => R p N≤2*(N:ℝ)^(-(q+1)))).mpr
    (fun p _ => H p)
  filter_upwards [HH,eventually_ge_atTop (max 1 (2*J.card))] with N hHN hN
  have hx : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  unfold sharedBFLSideBad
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

theorem sharedBFL_regularSide_box {M N : ℕ} {η : ℝ} (z : TrackingState)
    (p : List LadderLetter) (s t : LadderState) (b : ℕ)
    (hprefix : p.length≤3*M-1) (hp : ladderRun emptyLadder p=some s) (hpn : p≠[])
    (hb : b<s.last-1) (hO : s.other=some b)
    (ht : ladderRun s (.one::List.replicate (M-2) .zero)=some t)
    (htG : LadderGood t) (r : ℕ→Fin N) (hr : Set.InjOn r (regularRoleRoots (s.last-1) (M-2)))
    (hi : z.index≤sharedBFLH N) (hGood : ¬sharedBFLSideBad M N η z) :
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

theorem sharedBFL_exceptionalSide_box {M N : ℕ} {η : ℝ} (z : TrackingState)
    (p : List LadderLetter) (s t : LadderState)
    (hprefix : p.length≤3*M-1) (hp : ladderRun emptyLadder p=some s)
    (ht : ladderRun s (.escape::.one::.one::.one::List.replicate (M-3) .zero)=some t)
    (htG : LadderGood t) (r : ℕ→Fin N) (hr : Set.InjOn r (exceptionalRoleRoots s.last (M-3)))
    (hi : z.index≤sharedBFLH N) (hGood : ¬sharedBFLSideBad M N η z) :
    let F := exceptionalForwardSideFan s.last (M-3)
    let ref := (N:ℝ)^(M-3+2)*(sharedBFLp N z.index)^F.edges.card
    |((fullSideLadderRoster t htG (exceptionalRoleRoots s.last (M-3)) r z.graph).card:ℝ)-ref| <
      (N:ℝ)^(-η)*ref := by
  dsimp only
  apply lt_of_not_ge
  intro h
  exact hGood ⟨p,(mem_bflWordBall _ _).mpr hprefix,Or.inr ⟨s,t,hp,ht,r,hr,hi,h⟩⟩

end JSP960.BookPrivateCavity


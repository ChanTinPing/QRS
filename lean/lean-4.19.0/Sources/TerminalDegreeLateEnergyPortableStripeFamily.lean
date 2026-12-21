module

public import BookPrivateCavityBFLSignedFamily
public import TerminalDegreeLateEnergyPortableAllAux
@[expose] public section
namespace JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookSingleSurvival.IntegerCut
open Filter Real Asymptotics JSP960.RemovalTerminalLaw JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Topology BigOperators

theorem portableBFLBeforeStrips_iff (cutoff : ℝ) (N M : ℕ) (γ : ℝ) (z : TrackingState) :
    portableBFLBeforeStrips cutoff N M γ z.index z.graph ↔
      z.index≤actualCut cutoff N ∧ physicalCompleteStateOK N z ∧ sharedBFLStripe N M γ z := by
  cases z
  rfl


def portableBFLNoiseStop (cutoff : ℝ) (N M : ℕ) (γ a η ηD ηS ε : ℝ) (z : TrackingState) : Prop :=
  ¬portableBFLBeforeStrips cutoff N M γ z.index z.graph ∨ portableBFLAllAuxBad cutoff N M γ a η ηD ηS ε z

theorem eventually_portableBFL_width (M : ℕ) (hM : 3≤M)
    {cutoff : ℝ} (hc0 : 0≤cutoff) (hc1 : cutoff<1/2) (hMcut : 1/(M:ℝ)≤cutoff) {γ : ℝ} (hγ : 0<γ) :
    ∀ᶠ N : ℕ in atTop, ∀ i≤actualCut cutoff N,∀ w, BFLBoundedWord M w →
      sharedBFLζ N M γ i*(w.length:ℝ)*(3:ℝ)^(3*M)≤1/512 := by
  let C : ℝ := ((3*M:ℕ):ℝ)*(3:ℝ)^(3*M)
  have H := ((tendsto_rpow_neg_atTop hγ).mul_const C).eventually
    (eventually_le_nhds (show 0*C<(1:ℝ)/512 by norm_num))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually H,eventually_ge_atTop (12:ℕ)]
    with N hHN hN i hi w hw
  have hh := (portableBFL_zeta_bound (γ:=γ) hN hi hc0 hc1.le hMcut)
  have hL : (w.length:ℝ)≤((3*M:ℕ):ℝ) := by
    exact_mod_cast ((BFLBoundedWord_length_le M hM hw).trans (Nat.sub_le _ _))
  calc
    _ ≤ (N:ℝ)^(-γ)*((3*M:ℕ):ℝ)*(3:ℝ)^(3*M) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hh.2 hL (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = (N:ℝ)^(-γ)*C := by dsimp [C]; ring
    _ ≤ _ := hHN

set_option maxHeartbeats 1900000 in
theorem eventually_portableBFL_physical_word_guard
    (M : ℕ) (hM : 3≤M) {cutoff : ℝ} (hc0 : 0≤cutoff) (hc1 : cutoff<1/2) (hMcut : 1/(M:ℝ)≤cutoff)
    {γ a η ηD ηS ε : ℝ} (hγ : 0<γ) :
    ∀ᶠ N : ℕ in atTop,
      ∀ (w : List LadderLetter), BFLBoundedWord M w →
      ∀ (a₀ b₀ : Fin N),a₀≠b₀ →
      ∀ z : TrackingState, ¬portableBFLNoiseStop cutoff N M γ a η ηD ηS ε z →
      let t := bflWordState w
      let ht := bflWordState_good w
      (bflRootedCopies t ht.1 N a₀ b₀ z.graph:ℝ)≤2*bflNoiseScale t N (N.choose 2:ℝ) z.index ∧
      ∀ (pin : Fin (t.last+1)) (tip : Fin N), 1<pin.val →
        rootedExtCount (bflNoisePinRoster t ht a₀ b₀ pin tip) (bflTestEdges t) z.graph≤
          bflNoisePinCap t N (N.choose 2:ℝ) ε z.index := by
  have HW := eventually_portableBFL_width M hM hc0 hc1 hMcut hγ
  filter_upwards [HW,eventually_ge_atTop (12:ℕ)] with N HWN hN w hw a₀ b₀ hab z hStop
  dsimp only
  have hG : portableBFLBeforeStrips cutoff N M γ z.index z.graph := Classical.not_not.mp (fun hn => hStop (Or.inl hn))
  have hP : ¬portableBFLPinsBad cutoff N M ε z := fun hp => hStop (Or.inr
    (Or.inr (Or.inr (Or.inr ⟨hG,hp⟩))))
  have hx : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hp : 0<sharedBFLp N z.index := (Real.rpow_pos_of_pos hx _).trans_le
    (portableBFL_density_ceil hN hG.1 hc0 hc1.le hMcut)
  have hζ := (portableBFL_zeta_bound (γ:=γ) hN hG.1 hc0 hc1.le hMcut).1
  have hRat := bflRole_actual_count_ratios_before_exit hM (sharedBFLp N)
    (sharedBFLζ N M γ) z a₀ b₀ hab w hw hp hζ (HWN z.index hG.1 w hw)
    ((portableBFLBeforeStrips_iff cutoff N M γ z).mp hG).2.2
  dsimp only at hRat
  refine ⟨hRat.2.1.trans ?_,?_⟩
  · have hh : 0≤bflNoiseScale (bflWordState w) N (N.choose 2:ℝ) z.index :=
      (bflTemplateScale_pos _ _ hx hp _).le
    exact mul_le_mul_of_nonneg_right (by norm_num) hh
  · intro pin tip hpin
    obtain ⟨t,ht⟩ := ladderWordAllowed_constructor w hw.1
    have hT := bflWordState_of_actual w t ht
    have H := portableBFL_pin_box z w t ht (BFLBoundedWord_length_le M hM hw)
      ((ladderRun_good_count _ _ _ (show LadderGood emptyLadder by simp [emptyLadder,LadderGood]) ht).1)
      (hT ▸ sharedBFL_word_incoming w) (hT ▸ bflWordState_no_root_edge w)
      hG.1 hP a₀ b₀
    -- Dependent transport of the pinned label is definitional up to the word state.
    cases hT
    exact (H pin tip hpin).le


theorem portableBFL_aux_stop_congr (cutoff : ℝ) (N M : ℕ) (γ : ℝ) (P : TrackingState→Prop) :
    trackingHit (physicalCompleteOffers N) ∅
      (fun z => actualCut cutoff N≤z.index ∨ ¬sharedBFLStripe N M γ z)
      P (actualCut cutoff N) (physicalCompleteTrackingState N) =
    trackingHit (physicalCompleteOffers N) ∅
      (fun z => ¬portableBFLBeforeStrips cutoff N M γ z.index z.graph)
      P (actualCut cutoff N) (physicalCompleteTrackingState N) := by
  apply trackingHit_stop_congr_until_cut _ ∅ _ _ _ (physicalCompleteStateOK N)
    (actualCut cutoff N) (actualCut cutoff N) _
    (physicalCompleteStateOK_start N) (by simp [physicalCompleteTrackingState])
  · intro z a hz ha
    exact physicalCompleteStateOK_next hz (Finset.mem_filter.mp ha).2.1
  · intro z hz hi
    rw [portableBFLBeforeStrips_iff]
    have hT : ¬actualCut cutoff N≤z.index := by omega
    simp only [hi.le,hz,hT,false_or,true_and]

theorem eventually_portableBFL_stripe_failure_from_conditional
    (M : ℕ) (hM : 3≤M) {cutoff : ℝ} (hc0 : 0≤cutoff) (hc1 : cutoff<1/2) (hMcut : 1/(M:ℝ)≤cutoff)
    {γ γ' a η ηD ηS ε : ℝ} (hΓ : γ'<γ) (ha : 0<a) (haγ : a<γ)
    (haM : a+γ<2/(M:ℝ)) (hη : 0<η) (hηγ' : η<γ')
    (hηM : η<1/(12*(M:ℝ))) (hηD : 0<ηD) (hηD' : ηD<γ') (hηD4 : ηD<1/4)
    (hηS : 0<ηS) (hηS' : ηS<γ') (hηSM : ηS<1/(2*(M:ℝ))) (hε : 0<ε)
    (q : ℝ) (hq : 0≤q)
    (hSigned : ∀ᶠ N : ℕ in atTop,
      trackingHit (physicalCompleteOffers N) ∅
        (fun z => actualCut cutoff N≤z.index ∨
          portableBFLAllAuxBad cutoff N M γ a η ηD ηS ε z ∨ ¬physicalCompleteStateOK N z)
        (fun z => ¬sharedBFLStripe N M γ z) (actualCut cutoff N) (physicalCompleteTrackingState N) ≤
          (N:ℝ)^(-(q+1))) :
    ∀ᶠ N : ℕ in atTop,
      trackingHit (physicalCompleteOffers N) ∅ (fun z => actualCut cutoff N≤z.index)
        (fun z => ¬sharedBFLStripe N M γ z) (actualCut cutoff N) (physicalCompleteTrackingState N) ≤
          (N:ℝ)^(-q) := by
  have hA := eventually_portableBFL_allAux_before_strips M hM hc0 hc1 hMcut hΓ ha haγ haM
    hη hηγ' hηM hηD hηD' hηD4 hηS hηS' hηSM hε (q+1) (by positivity)
  filter_upwards [hA,hSigned,eventually_ge_atTop (2:ℕ)] with N hAN hSN hN
  let T := physicalCompleteOffers N
  let s := physicalCompleteTrackingState N
  let H := actualCut cutoff N
  let P (z : TrackingState) := ¬sharedBFLStripe N M γ z
  let Q := portableBFLAllAuxBad cutoff N M γ a η ηD ηS ε
  let G (z : TrackingState) := H≤z.index
  have hT := trackingHit_competing_guards T ∅ G P Q H s
  have hPN : trackingHit T ∅ (fun z => G z ∨ Q z) P H s ≤ (N:ℝ)^(-(q+1)) := by
    rw [←physicalComplete_trackingHit_add_sound_stop (fun z => G z ∨ Q z) P H s
      (physicalCompleteStateOK_start N)]
    have he : (fun z => (G z ∨ Q z) ∨ ¬physicalCompleteStateOK N z) =
        (fun z => G z ∨ Q z ∨ ¬physicalCompleteStateOK N z) := by
      funext z
      exact propext or_assoc
    rw [he]
    exact hSN
  have hQN : trackingHit T ∅ (fun z => G z ∨ P z) Q H s ≤ (N:ℝ)^(-(q+1)) := by
    rw [portableBFL_aux_stop_congr cutoff N M γ Q]
    exact hAN
  refine (trackingHit_mono T ∅ G P (fun z => P z ∨ Q z) (fun _ => Or.inl) H s).trans
    (hT.trans ((add_le_add hPN hQN).trans ?_))
  have hx2 : (2:ℝ)≤N := by exact_mod_cast hN
  have hx : (0:ℝ)<N := by linarith
  rw [show -(q+1)= -q + -1 by ring,Real.rpow_add hx,Real.rpow_neg_one]
  rw [show (N:ℝ)^(-q)*(N:ℝ)⁻¹+(N:ℝ)^(-q)*(N:ℝ)⁻¹=(2*(N:ℝ)⁻¹)*(N:ℝ)^(-q) by ring]
  refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans_eq (one_mul _)
  rw [←div_eq_mul_inv]
  exact (div_le_one hx).mpr hx2


def portableBFLPhysicalDrift (cutoff : ℝ) (N M : ℕ) (γ a η ηD ηS ε : ℝ) : Prop :=
  ∀ (z : TrackingState), ¬portableBFLNoiseStop cutoff N M γ a η ηD ηS ε z → z.index<actualCut cutoff N →
  ∀ (a₀ b₀ : Fin N), a₀≠b₀ →
  ∀ (u : List LadderLetter) (c : LadderLetter) (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t),
    ladderRun emptyLadder u=some s → ladderStep s c=some t → BFLBoundedWord M (u++[c]) →
  ∀ (sign : ℝ), |sign|=1 →
    let ω := bflSignedWeight M (u++[c]).length (escapeCount (u++[c]))
    let score := bflNoiseScore t s ht hs a₀ b₀ M γ (N.choose 2:ℝ)
    let T := physicalCompleteOffers N
    (1-1/(4*(t.edges.card:ℝ)))*ω≤sign*score z →
    sign*score z<ω →
    (ordinaryChoices T z.graph ∅).Nonempty →
    (∑ j∈ordinaryChoices T z.graph ∅,
      (sign*score (trackingNext T ∅ z j)-sign*score z))/((ordinaryChoices T z.graph ∅).card:ℝ)≤0

theorem portableBFL_oriented_drift_of_physical {cutoff : ℝ} {N M : ℕ} {γ a η ηD ηS ε : ℝ}
    {w : List LadderLetter} (hw : BFLBoundedWord M w) (hne : w≠[]) (σ : Bool)
    (a₀ b₀ : Fin N) (hab : a₀≠b₀) (hPhysical : portableBFLPhysicalDrift cutoff N M γ a η ηD ηS ε)
    (z : TrackingState) (hStop : ¬portableBFLNoiseStop cutoff N M γ a η ηD ηS ε z) (hi : z.index<actualCut cutoff N) :
    let score := bflOrientedRawScore M γ (N.choose 2:ℝ) w σ a₀ b₀
    let T := physicalCompleteOffers N
    bflPhysicalStripLow M w≤score z →
    score z<bflSignedWeight M w.length (escapeCount w) →
    (ordinaryChoices T z.graph ∅).Nonempty →
    (∑ j∈ordinaryChoices T z.graph ∅,
      (score (trackingNext T ∅ z j)-score z))/((ordinaryChoices T z.graph ∅).card:ℝ)≤0 := by
  dsimp only
  intro hlo hup hlive
  have Hpre := List.dropLast_append_getLast hne
  let u := w.dropLast
  let c := w.getLast hne
  have hw' : BFLBoundedWord M (u++[c]) := by change BFLBoundedWord M (w.dropLast++[w.getLast hne]); rwa [Hpre]
  have hu : LadderWordAllowed u := ladderWordAllowed_prefix u [c] hw'.1
  obtain ⟨s,hs⟩ := ladderWordAllowed_constructor u hu
  obtain ⟨t,ht⟩ := ladderWordAllowed_constructor (u++[c]) hw'.1
  have hc : ladderStep s c=some t := by
    rw [ladderRun_append,hs] at ht
    cases hC : ladderStep s c <;> simp_all [ladderRun]
  have hSG := (ladderRun_good_count _ _ _ (show LadderGood emptyLadder by simp [emptyLadder,LadderGood]) hs).1
  have hTG := (ladderStep_good_count _ _ _ hSG hc).1
  have HE (v : TrackingState) :
      bflOrientedRawScore M γ (N.choose 2:ℝ) w σ a₀ b₀ v =
        bflStripSign σ*bflNoiseScore t s hTG hSG a₀ b₀ M γ (N.choose 2:ℝ) v := by
    exact (show u++[c]=w from Hpre) ▸
      sharedBFL_oriented_score_append M γ (N.choose 2:ℝ) u c s t hSG hTG hs hc σ a₀ b₀ v
  simp_rw [HE]
  have hlow := sharedBFL_oriented_low_append M u c t ht
  rw [show u++[c]=w from Hpre] at hlow
  have H := hPhysical z hStop hi a₀ b₀ hab u c s t hSG hTG hs hc hw' (bflStripSign σ)
    (abs_bflStripSign σ)
  dsimp only at H
  rw [show u++[c]=w from Hpre] at H
  rw [HE,hlow] at hlo
  rw [HE] at hup
  exact H hlo hup hlive


set_option maxHeartbeats 3100000 in
theorem eventually_portableBFL_signed_family_of_physical
    (M : ℕ) (hM : 3≤M) {cutoff : ℝ} (hc0 : 0≤cutoff) (hc1 : cutoff<1/2) (hMcut : 1/(M:ℝ)≤cutoff)
    {γ γ' a η ηD ηS ε bPow : ℝ} (hγ : 0<γ) (hγSmall : γ<1/2+1/(M:ℝ))
    (hΓ : γ'<γ) (hγ' : 0<γ') (hε : 0≤ε)
    (hbPow : 0<bPow) (hSlack : bPow<2/(M:ℝ)-ε-2*γ) (q : ℝ) (hq : 0≤q)
    (hPhys : ∀ᶠ N : ℕ in atTop,portableBFLPhysicalDrift cutoff N M γ a η ηD ηS ε) :
    ∀ᶠ N : ℕ in atTop,
      trackingHit (physicalCompleteOffers N) ∅
        (fun z => actualCut cutoff N≤z.index ∨
          portableBFLAllAuxBad cutoff N M γ a η ηD ηS ε z ∨ ¬physicalCompleteStateOK N z)
        (fun z => ¬sharedBFLStripe N M γ z) (actualCut cutoff N) (physicalCompleteTrackingState N) ≤
          (N:ℝ)^(-q) := by
  let W := bflTrackedWords M
  have hBase := bflEventually_family_hit M hM γ ε bPow (q+3) hε hγ.le hbPow hSlack (by positivity)
  have hRows := eventually_portableBFL_uniform_rows M hM hc0 hc1.le hMcut hΓ
  have hWord := eventually_portableBFL_physical_word_guard M hM hc0 hc1 hMcut
    (a:=a) (η:=η) (ηD:=ηD) (ηS:=ηS) (ε:=ε) hγ
  have hThin := eventually_side_thin_numerics M (6*M+1) hM hγ'
  let I (w : List LadderLetter) (N : ℕ) : Prop := ∀ σ : Bool,∀ a₀ b₀ : Fin N,a₀≠b₀ →
    bflOrientedRawScore M γ (N.choose 2:ℝ) w σ a₀ b₀ (physicalCompleteTrackingState N)<
        bflPhysicalStripLow M w
  have hI : ∀ w∈W, ∀ᶠ N : ℕ in atTop, I w N := by
    intro w hw
    obtain ⟨hW,hne⟩ := (mem_bflTrackedWords M hM w).mp hw
    unfold I
    rw [Filter.eventually_all]
    intro σ
    exact eventually_sharedBFL_oriented_start M γ hγSmall w σ hW hne
  have hIE := (Filter.eventually_all_finset W).mpr hI
  filter_upwards [hBase,hRows,hWord,hThin,hIE,hPhys,eventually_ge_atTop (max 12 (2*W.card))]
    with N hBN hRN hWN hTN hIN hPN hN
  let T := physicalCompleteOffers N
  let s := physicalCompleteTrackingState N
  let H := actualCut cutoff N
  let x : ℝ := N
  let m₀ := (N.choose 2:ℝ)
  let δ := x^(-γ')
  let stop := portableBFLNoiseStop cutoff N M γ a η ηD ηS ε
  let P (z : TrackingState) := ¬sharedBFLStripe N M γ z
  let stopFull (z : TrackingState) := H≤z.index ∨
    portableBFLAllAuxBad cutoff N M γ a η ηD ηS ε z ∨ ¬physicalCompleteStateOK N z
  have hN12 : 12≤N := (le_max_left _ _).trans hN
  have hx : 0<x := by
    change (0:ℝ)<(N:ℝ)
    exact_mod_cast (show 0<N by omega)
  have hδ : 0≤δ := Real.rpow_nonneg hx.le _
  obtain ⟨hH,hLo,hMass,hp,_,_⟩ := portableBFL_cutoff_numerics hN12 hc0 hc1.le hMcut
  have htn := hTN m₀ δ H hLo hδ le_rfl hp
  dsimp only at htn
  obtain ⟨hm,hBig,hmN,_,_,hδ1,_,hlog⟩ := htn
  have hCap:= hBN m₀ δ T stop s H hδ hδ1 (show H≤N^2 by omega) (by linarith only [hm]) hmN hlog hp (by
    intro j hj
    rcases j with ⟨w,⟨⟨a₀,b₀⟩,σ⟩⟩
    dsimp only at *
    have hwMem := bflCatalogue_mem_word (w,(a₀,b₀),σ) hj
    obtain ⟨hw,hne⟩ := (mem_bflTrackedWords M hM w).mp hwMem
    have hab : a₀≠b₀ := (Finset.mem_filter.mp hj).2
    have Hpre := List.dropLast_append_getLast hne
    have hwD : BFLBoundedWord M w.dropLast :=
      BFLBoundedWord_prefix M hM w.dropLast [w.getLast hne] (by rw [Hpre]; exact hw)
    have hLs : BFLBoundedWord M (bflSignedLadderLeft w σ) := by
      unfold bflSignedLadderLeft
      split <;> assumption
    have hRs : BFLBoundedWord M (bflSignedLadderRight w σ) := by
      unfold bflSignedLadderRight
      split <;> assumption
    have hsize (v : List LadderLetter) (hv : BFLBoundedWord M v) :
        6*(((bflWordState v).edges.card+1:ℕ):ℝ)≤m₀-3*(H:ℝ) := by
      have h := sharedBFL_word_edges_le v
      have hB := BFLBoundedWord_length_le M hM hv
      refine le_trans ?_ hBig
      exact_mod_cast (show 6*((bflWordState v).edges.card+1)≤6*(6*M+1) by omega)
    refine ⟨hsize _ hLs,hsize _ hRs,hIN w hwMem σ a₀ b₀ hab,?_ ,
      fun z hSt hi => portableBFL_oriented_drift_of_physical hw hne σ a₀ b₀ hab hPN z hSt hi⟩
    intro z hz _
    have hG : portableBFLBeforeStrips cutoff N M γ z.index z.graph :=
      Classical.not_not.mp (fun hh => hz (Or.inl hh))
    obtain ⟨hNo,hMa,_,_,hR⟩ := hRN z.index z.graph hG
    obtain ⟨hL,hLP⟩ := hWN (bflSignedLadderLeft w σ) hLs a₀ b₀ hab z hz
    obtain ⟨hR',hRP⟩ := hWN (bflSignedLadderRight w σ) hRs a₀ b₀ hab z hz
    refine ⟨hNo,hMa,?_,hL,hR',hLP,hRP⟩
    intro e he
    have HH := hR e he
    have hEq : (N:ℝ)/(N.choose 2:ℝ)^2*((N.choose 2:ℝ)-3*(z.index:ℝ))^2=
        (N:ℝ)*(bflNoiseDensity m₀ z.index)^2 := by
      dsimp [bflNoiseDensity,m₀]
      ring
    rwa [hEq] at HH)
  have hIntro (z : TrackingState) (hi : z.index≤H) : P z ↔
      ∃ j∈bflStripCatalogue N M,z.index≤H ∧
        1≤bflPhysicalStripScore N M (sharedBFLp N) (sharedBFLζ N M γ) j z := by
    unfold P sharedBFLStripe
    classical
    push_neg
    constructor
    · rintro ⟨j,hj,hb⟩
      exact ⟨j,hj,hi,hb⟩
    · rintro ⟨j,hj,_,hb⟩
      exact ⟨j,hj,hb⟩
  have hCong : trackingHit T ∅ (fun z => stop z ∨ H≤z.index) P H s =
      trackingHit T ∅ (fun z => stop z ∨ H≤z.index)
        (fun z => ∃ j∈bflStripCatalogue N M,z.index≤H ∧
          1≤bflPhysicalStripScore N M (sharedBFLp N) (sharedBFLζ N M γ) j z) H s :=
    JSP960.BookJointSurvival.Timeline.trackingHit_congr_on_reached_prefix T ∅ _ _ _ (fun _ => True)
      H H s trivial (by simp [s,physicalCompleteTrackingState]) (fun _ _ _ _ => trivial)
      (fun z _ hz => hIntro z hz)
  have hStopEq : trackingHit T ∅ stopFull P H s =
       trackingHit T ∅ (fun z => stop z ∨ H≤z.index) P H s := by
    apply trackingHit_stop_congr_before_event
    intro z hz
    have hP : sharedBFLStripe N M γ z := Classical.not_not.mp hz
    change _ ↔ (¬portableBFLBeforeStrips cutoff N M γ z.index z.graph ∨
      portableBFLAllAuxBad cutoff N M γ a η ηD ηS ε z) ∨ H≤z.index
    rw [portableBFLBeforeStrips_iff]
    by_cases hh : H≤z.index
    · tauto
    · have hT : z.index≤H := by omega
      simp [stopFull,hh,hP,hT]
      tauto
  change trackingHit T ∅ stopFull P H s≤x^(-q)
  rw [hStopEq,hCong]
  refine hCap.trans ?_
  have hC : ((W.card*(N*N*2):ℕ):ℝ)≤x^3 := by
    have hh : 2*W.card≤N := (le_max_right ..).trans hN
    have h : W.card*(N*N*2)≤N^3 := by
      calc
        _ = (2*W.card)*(N*N) := by ring
        _ ≤ N*(N*N) := Nat.mul_le_mul_right _ hh
        _ = _ := by ring
    change ((W.card*(N*N*2):ℕ):ℝ)≤(N:ℝ)^3
    exact_mod_cast h
  refine (mul_le_mul_of_nonneg_right hC (by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast,←Real.rpow_add hx]
  congr 1
  push_cast
  ring

theorem eventually_portableBFL_unconditional_from_physical
    (M : ℕ) (hM : 3≤M) {cutoff : ℝ} (hc0 : 0≤cutoff) (hc1 : cutoff<1/2) (hMcut : 1/(M:ℝ)≤cutoff)
    {γ γ' a η ηD ηS ε bPow : ℝ} (hΓ : γ'<γ) (ha : 0<a) (haγ : a<γ)
    (haM : a+γ<2/(M:ℝ)) (hη : 0<η) (hηγ' : η<γ')
    (hηM : η<1/(12*(M:ℝ))) (hηD : 0<ηD) (hηD' : ηD<γ') (hηD4 : ηD<1/4)
    (hηS : 0<ηS) (hηS' : ηS<γ') (hηSM : ηS<1/(2*(M:ℝ))) (hε : 0<ε)
    (hbPow : 0<bPow) (hSlack : bPow<2/(M:ℝ)-ε-2*γ)
    (q : ℝ) (hq : 0≤q)
    (hPhys : ∀ᶠ N : ℕ in atTop,portableBFLPhysicalDrift cutoff N M γ a η ηD ηS ε) :
    ∀ᶠ N : ℕ in atTop,
      trackingHit (physicalCompleteOffers N) ∅ (fun z => actualCut cutoff N≤z.index)
        (fun z => ¬sharedBFLStripe N M γ z) (actualCut cutoff N) (physicalCompleteTrackingState N) ≤
          (N:ℝ)^(-q) := by
  have hγ' : 0<γ' := hη.trans hηγ'
  have hγ : 0<γ := hγ'.trans hΓ
  have hsmall : γ<1/2+1/(M:ℝ) := by
    rw [show 2/(M:ℝ)=2*(1/(M:ℝ)) by ring] at haM
    linarith only [ha,haM,hMcut,hc1]
  exact eventually_portableBFL_stripe_failure_from_conditional M hM hc0 hc1 hMcut hΓ ha haγ haM
    hη hηγ' hηM hηD hηD' hηD4 hηS hηS' hηSM hε q hq
    (eventually_portableBFL_signed_family_of_physical M hM hc0 hc1 hMcut hγ hsmall hΓ hγ' hε.le hbPow hSlack
      (q+1) (by positivity) hPhys)


#print axioms eventually_portableBFL_unconditional_from_physical
end JSP960.BookPrivateCavity

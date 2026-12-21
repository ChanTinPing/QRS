module

public import BookPrivateCavityBFLSignedPhysical
public import BookPrivateCavityBFLForwardSideCutoff
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Real Asymptotics JSP960.RemovalTerminalLaw JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Topology BigOperators

def sharedBFLPhysicalDrift (N M : ℕ) (γ a η ηD ηS ε : ℝ) : Prop :=
  ∀ (z : TrackingState), ¬sharedBFLNoiseStop N M γ a η ηD ηS ε z → z.index<sharedBFLH N →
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

theorem sharedBFL_oriented_drift_of_physical {N M : ℕ} {γ a η ηD ηS ε : ℝ}
    {w : List LadderLetter} (hw : BFLBoundedWord M w) (hne : w≠[]) (σ : Bool)
    (a₀ b₀ : Fin N) (hab : a₀≠b₀) (hPhysical : sharedBFLPhysicalDrift N M γ a η ηD ηS ε)
    (z : TrackingState) (hStop : ¬sharedBFLNoiseStop N M γ a η ηD ηS ε z) (hi : z.index<sharedBFLH N) :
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

theorem sharedBFL_word_edges_le (w : List LadderLetter) : (bflWordState w).edges.card≤2*w.length := by
  unfold bflWordState
  cases H : ladderRun emptyLadder w with
  | none => simp [emptyLadder]
  | some t =>
    change t.edges.card≤2*w.length
    have h := (ladder_count_exponents t w H).2
    omega

theorem trackingHit_stop_congr_before_event (T : Finset Offer) (F : Finset Edge)
    (stop stop' P : TrackingState→Prop) (n : ℕ) (s : TrackingState)
    (h : ∀ z, ¬P z → (stop z ↔ stop' z)) :
    trackingHit T F stop P n s=trackingHit T F stop' P n s := by
  classical
  induction n generalizing s with
  | zero => simp only [trackingHit_zero]
  | succ n ih =>
    by_cases hp : P s
    · rw [trackingHit_now T F stop _ _ _ hp,trackingHit_now T F stop' _ _ _ hp]
    have hf := h s hp
    by_cases hS : stop s ∨ ¬(ordinaryChoices T s.graph F).Nonempty
    · rw [trackingHit_stop T F stop _ _ _ hp hS,trackingHit_stop T F stop' _ _ _ hp (by tauto)]
    · have hGo : (ordinaryChoices T s.graph F).Nonempty := by tauto
      rw [trackingHit_go T F stop _ _ _ hp (by tauto) hGo,
        trackingHit_go T F stop' _ _ _ hp (by tauto) hGo]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => ih _


set_option maxHeartbeats 3100000 in
theorem eventually_sharedBFL_signed_family_of_physical
    (M : ℕ) (hM : 3≤M) (hMcut : 1/(M:ℝ)≤1/10000000000)
    {γ γ' a η ηD ηS ε bPow : ℝ} (hγ : 0<γ) (hγSmall : γ<1/2+1/(M:ℝ))
    (hΓ : γ'<γ) (hγ' : 0<γ') (hε : 0≤ε)
    (hbPow : 0<bPow) (hSlack : bPow<2/(M:ℝ)-ε-2*γ) (q : ℝ) (hq : 0≤q)
    (hPhys : ∀ᶠ N : ℕ in atTop,sharedBFLPhysicalDrift N M γ a η ηD ηS ε) :
    ∀ᶠ N : ℕ in atTop,
      trackingHit (physicalCompleteOffers N) ∅
        (fun z => sharedBFLH N≤z.index ∨
          sharedBFLAllAuxBad N M γ a η ηD ηS ε z ∨ ¬physicalCompleteStateOK N z)
        (fun z => ¬sharedBFLStripe N M γ z) (sharedBFLH N) (physicalCompleteTrackingState N) ≤
          (N:ℝ)^(-q) := by
  let W := bflTrackedWords M
  have hBase := bflEventually_family_hit M hM γ ε bPow (q+3) hε hγ.le hbPow hSlack (by positivity)
  have hRows := eventually_sharedBFL_uniform_rows M hM hMcut hΓ
  have hWord := eventually_sharedBFL_physical_word_guard M hM hMcut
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
  let H := sharedBFLH N
  let x : ℝ := N
  let m₀ := (N.choose 2:ℝ)
  let δ := x^(-γ')
  let stop := sharedBFLNoiseStop N M γ a η ηD ηS ε
  let P (z : TrackingState) := ¬sharedBFLStripe N M γ z
  let stopFull (z : TrackingState) := H≤z.index ∨
    sharedBFLAllAuxBad N M γ a η ηD ηS ε z ∨ ¬physicalCompleteStateOK N z
  have hN12 : 12≤N := (le_max_left _ _).trans hN
  have hx : 0<x := by
    change (0:ℝ)<(N:ℝ)
    exact_mod_cast (show 0<N by omega)
  have hδ : 0≤δ := Real.rpow_nonneg hx.le _
  obtain ⟨hH,hLo,hMass,hp,_,_⟩ := sharedBFL_cutoff_numerics hN12 hMcut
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
      fun z hSt hi => sharedBFL_oriented_drift_of_physical hw hne σ a₀ b₀ hab hPN z hSt hi⟩
    intro z hz _
    have hG : sharedBFLBeforeStrips N M γ z.index z.graph :=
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
    push Not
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
    change _ ↔ (¬sharedBFLBeforeStrips N M γ z.index z.graph ∨
      sharedBFLAllAuxBad N M γ a η ηD ηS ε z) ∨ H≤z.index
    rw [sharedBFLBeforeStrips_iff]
    by_cases hh : H≤z.index
    · tauto
    · have hT : z.index≤H := by omega
      simp [stopFull,hh,hP]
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

theorem eventually_sharedBFL_unconditional_from_physical
    (M : ℕ) (hM : 3≤M) (hMcut : 1/(M:ℝ)≤1/10000000000)
    {γ γ' a η ηD ηS ε bPow : ℝ} (hΓ : γ'<γ) (ha : 0<a) (haγ : a<γ)
    (haM : a+γ<2/(M:ℝ)) (hη : 0<η) (hηγ' : η<γ')
    (hηM : η<1/(12*(M:ℝ))) (hηD : 0<ηD) (hηD' : ηD<γ') (hηD4 : ηD<1/4)
    (hηS : 0<ηS) (hηS' : ηS<γ') (hηSM : ηS<1/(2*(M:ℝ))) (hε : 0<ε)
    (hbPow : 0<bPow) (hSlack : bPow<2/(M:ℝ)-ε-2*γ)
    (q : ℝ) (hq : 0≤q)
    (hPhys : ∀ᶠ N : ℕ in atTop,sharedBFLPhysicalDrift N M γ a η ηD ηS ε) :
    ∀ᶠ N : ℕ in atTop,
      trackingHit (physicalCompleteOffers N) ∅ (fun z => sharedBFLH N≤z.index)
        (fun z => ¬sharedBFLStripe N M γ z) (sharedBFLH N) (physicalCompleteTrackingState N) ≤
          (N:ℝ)^(-q) := by
  have hγ' : 0<γ' := hη.trans hηγ'
  have hγ : 0<γ := hγ'.trans hΓ
  have hsmall : γ<1/2+1/(M:ℝ) := by
    rw [show 2/(M:ℝ)=2*(1/(M:ℝ)) by ring] at haM
    linarith only [ha,haM,hMcut]
  exact eventually_sharedBFL_stripe_failure_from_conditional M hM hMcut hΓ ha haγ haM
    hη hηγ' hηM hηD hηD' hηD4 hηS hηS' hηSM hε q hq
    (eventually_sharedBFL_signed_family_of_physical M hM hMcut hγ hsmall hΓ hγ' hε.le hbPow hSlack
      (q+1) (by positivity) hPhys)

end JSP960.BookPrivateCavity


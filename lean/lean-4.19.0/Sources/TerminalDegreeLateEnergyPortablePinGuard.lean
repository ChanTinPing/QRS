module

public import TerminalDegreeLateEnergyPortableBFLNumerics
public import BookPrivateCavityBFLActualPinFamily
@[expose] public section
namespace JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM
open Filter Real Asymptotics JSP960.RemovalTerminalLaw JSP960.RemovalProcess JSP960.TerminalInvariants
open JSP960.BookSingleSurvival.IntegerCut
open scoped Topology BigOperators

noncomputable def portableBFLWordPinBad (cutoff : ℝ) (N : ℕ) (ε : ℝ) (w : List LadderLetter)
    (z : TrackingState) : Prop :=
  ∃ (s : LadderState) (hRun : ladderRun emptyLadder w=some s),
    LadderIncomingTwo s ∧ (∀ e∈s.edges,1<e.2) ∧ z.index≤actualCut cutoff N ∧
    let hs := (ladderRun_good_count _ _ _ (show LadderGood emptyLadder by simp [emptyLadder,LadderGood]) hRun).1
    ∃ (a b : Fin N) (pin : Fin (s.last+1)) (tip : Fin N), 1<pin.val ∧
      bflNoisePinCap s N (N.choose 2:ℝ) ε z.index ≤
        rootedExtCount (bflNoisePinRoster s hs a b pin tip) (bflTestEdges s) z.graph

noncomputable def portableBFLPinsBad (cutoff : ℝ) (N M : ℕ) (ε : ℝ) (z : TrackingState) : Prop :=
  ∃ w∈bflWordBall (3*M-1),portableBFLWordPinBad cutoff N ε w z

set_option maxHeartbeats 1400000 in
theorem eventually_portableBFL_wordPins_before_strips (w : List LadderLetter)
    (M : ℕ) (hM : 3≤M) {cutoff : ℝ} (hc : 0≤cutoff) (hc1 : cutoff≤1/2) (hMcut : 1/(M:ℝ)≤cutoff) {γ γ' ε : ℝ}
    (hΓ : γ'<γ) (hγ' : 0<γ') (hε : 0<ε) (q : ℝ) (hq : 0≤q) :
    ∀ᶠ N : ℕ in atTop,
      trackingHit (physicalCompleteOffers N) ∅ (fun z => ¬portableBFLBeforeStrips cutoff N M γ z.index z.graph)
        (fun z => portableBFLBeforeStrips cutoff N M γ z.index z.graph ∧ portableBFLWordPinBad cutoff N ε w z)
        (actualCut cutoff N) (physicalCompleteTrackingState N) ≤ (N:ℝ)^(-q) := by
  classical
  by_cases hW : ∃ s, ladderRun emptyLadder w=some s ∧ LadderIncomingTwo s ∧ (∀ e∈s.edges,1<e.2)
  · obtain ⟨s,hs,hsi,hsr⟩ := hW
    have hg := (ladderRun_good_count _ _ _ (show LadderGood emptyLadder by simp [emptyLadder,LadderGood]) hs).1
    have H := eventually_bflNoise_all_root_pins s hg hsi hsr hε hq
    have HR := eventually_portableBFL_uniform_rows M hM hc hc1 hMcut hΓ
    have hCast : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have HL := hCast.eventually ((isLittleO_log_rpow_atTop hγ').bound (show (0:ℝ)<1 by norm_num))
    filter_upwards [H,HR,HL,eventually_ge_atTop (12:ℕ)] with N HN HRN hLN hN
    let m₀ := (N.choose 2:ℝ)
    let n := actualCut cutoff N
    let δ := (N:ℝ)^(-γ')
    let good := portableBFLBeforeStrips cutoff N M γ
    have hx1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    have hx : (0:ℝ)<N := by linarith
    have hδ : 0≤δ := Real.rpow_nonneg hx.le _
    obtain ⟨hn,_,hm,_,hD,hlog⟩ := portableBFL_cutoff_numerics hN hc hc1 hMcut
    have hδlog : δ*(Real.log m₀-Real.log (m₀-3*(n:ℝ)))≤1 := by
      rw [Real.norm_of_nonneg (Real.log_nonneg hx1),Real.norm_of_nonneg (by positivity),one_mul] at hLN
      refine (mul_le_mul_of_nonneg_left (hlog.trans hLN) hδ).trans_eq ?_
      dsimp [δ]
      rw [← Real.rpow_add hx,neg_add_cancel,Real.rpow_zero]
    have H' := HN (physicalCompleteOffers N) good (physicalCompleteTrackingState N) m₀ δ n rfl
      (show n≤N^2 by omega) (show 1≤m₀-3*(n:ℝ) by linarith only [hm]) hδ hδlog hD (by
        intro i G hg
        obtain ⟨hNo,hM,hNon,hLbl,hRows⟩ := HRN i G hg
        exact ⟨hNo,hM,hNon,fun e he => (hLbl e he).1,hRows⟩)
    refine (trackingHit_mono _ ∅ _ _ _ ?_ _ _).trans H'
    rintro z ⟨hG,t,ht,_,_,hi,a,b,pin,tip,hpin,hBad⟩
    have he : t=s := Option.some.inj (ht.symm.trans hs)
    subst t
    exact ⟨hi,hG,a,b,pin,tip,hpin,hBad⟩
  · filter_upwards with N
    let P (z : TrackingState) := portableBFLBeforeStrips cutoff N M γ z.index z.graph ∧
      portableBFLWordPinBad cutoff N ε w z
    have hZ : ∀ z, ¬P z := fun _ ⟨_,s,hs,hsi,hsr,_⟩ => hW ⟨s,hs,hsi,hsr⟩
    rw [trackingHit_future_impossible _ ∅ _ _ 0 (fun z hz => (hZ z hz).elim) _ _
      (Nat.zero_le _) (hZ _)]
    positivity

set_option maxHeartbeats 1400000 in
theorem eventually_portableBFL_pinsFamily_before_strips
    (M : ℕ) (hM : 3≤M) {cutoff : ℝ} (hc : 0≤cutoff) (hc1 : cutoff≤1/2) (hMcut : 1/(M:ℝ)≤cutoff) {γ γ' ε : ℝ}
    (hΓ : γ'<γ) (hγ' : 0<γ') (hε : 0<ε) (q : ℝ) (hq : 0≤q) :
    ∀ᶠ N : ℕ in atTop,
      trackingHit (physicalCompleteOffers N) ∅ (fun z => ¬portableBFLBeforeStrips cutoff N M γ z.index z.graph)
        (fun z => portableBFLBeforeStrips cutoff N M γ z.index z.graph ∧ portableBFLPinsBad cutoff N M ε z)
        (actualCut cutoff N) (physicalCompleteTrackingState N) ≤ (N:ℝ)^(-q) := by
  let J := bflWordBall (3*M-1)
  let P (w : List LadderLetter) (N : ℕ) (z : TrackingState) :=
    portableBFLBeforeStrips cutoff N M γ z.index z.graph ∧ portableBFLWordPinBad cutoff N ε w z
  have HH := (eventually_all_finset J (p:=fun w N =>
      trackingHit (physicalCompleteOffers N) ∅ (fun z => ¬portableBFLBeforeStrips cutoff N M γ z.index z.graph)
        (P w N) (actualCut cutoff N) (physicalCompleteTrackingState N) ≤ (N:ℝ)^(-(q+1)))).mpr
    (fun w _ => eventually_portableBFL_wordPins_before_strips w M hM hc hc1 hMcut hΓ hγ' hε (q+1) (by positivity))
  filter_upwards [HH,eventually_ge_atTop (max 1 J.card)] with N hHN hN
  have hx : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hIncl : ∀ z, portableBFLBeforeStrips cutoff N M γ z.index z.graph ∧ portableBFLPinsBad cutoff N M ε z →
      ∃ w∈J, P w N z := by
    rintro z ⟨hg,w,hw,hBad⟩
    exact ⟨w,hw,hg,hBad⟩
  refine (trackingHit_mono _ ∅ _ _ _ hIncl _ _).trans ?_
  refine (trackingHit_union J _ ∅ _ (fun w z => P w N z) _ _).trans ?_
  calc
    _ ≤ ∑ _w ∈ J,(N:ℝ)^(-(q+1)) := Finset.sum_le_sum hHN
    _ = (J.card:ℝ)*(N:ℝ)^(-(q+1)) := by simp
    _ ≤ (N:ℝ)*(N:ℝ)^(-(q+1)) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show J.card≤N from (le_max_right ..).trans hN)) (by positivity)
    _ = _ := by
      nth_rw 1 [←Real.rpow_one (N:ℝ)]
      rw [← Real.rpow_add hx]
      congr 1; ring

#print axioms eventually_portableBFL_pinsFamily_before_strips
end JSP960.BookPrivateCavity


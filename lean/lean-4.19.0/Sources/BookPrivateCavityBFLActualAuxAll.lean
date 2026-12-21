module

public import BookPrivateCavityBFLActualDegree
public import BookPrivateCavityBFLActualSideFamily
public import BookPrivateCavityBFLActualPinFamily
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Real Asymptotics JSP960.RemovalTerminalLaw JSP960.RemovalProcess
open scoped Topology

noncomputable def sharedBFLAllAuxBad (N M : ℕ) (γ a η ηD ηS ε : ℝ)
    (z : TrackingState) : Prop :=
  (sharedBFLQBad N M γ a z ∨ outerFamilyBad M N η z) ∨
    (sharedBFLDegreeBad N ηD z ∨
    (sharedBFLSideBad M N ηS z ∨
      (sharedBFLBeforeStrips N M γ z.index z.graph ∧ sharedBFLPinsBad N M ε z)))

theorem eventually_sharedBFL_allAux_before_strips
    (M : ℕ) (hM : 3≤M) (hMcut : 1/(M:ℝ)≤1/10000000000)
    {γ γ' a η ηD ηS ε : ℝ} (hΓ : γ'<γ) (ha : 0<a) (haγ : a<γ)
    (haM : a+γ<2/(M:ℝ)) (hη : 0<η) (hηγ' : η<γ')
    (hηM : η<1/(12*(M:ℝ))) (hηD : 0<ηD) (hηD' : ηD<γ') (hηD4 : ηD<1/4)
    (hηS : 0<ηS) (hηS' : ηS<γ') (hηSM : ηS<1/(2*(M:ℝ))) (hε : 0<ε) (q : ℝ) (hq : 0≤q) :
    ∀ᶠ N : ℕ in atTop,
      trackingHit (physicalCompleteOffers N) ∅
        (fun z => ¬sharedBFLBeforeStrips N M γ z.index z.graph)
        (sharedBFLAllAuxBad N M γ a η ηD ηS ε)
        (sharedBFLH N) (physicalCompleteTrackingState N) ≤ (N:ℝ)^(-q) := by
  have hA := eventually_sharedBFL_aux_before_strips M hM hMcut hΓ ha haγ haM hη hηγ' hηM (q+1)
  have hD := eventually_sharedBFL_degree_before_strips M hM hMcut hΓ hηD hηD4 hηD' (q+1)
  have hS := eventually_sharedBFL_sideFamily_before_strips M hM hMcut hΓ hηS hηS' hηSM (q+1)
    (by positivity)
  have hP := eventually_sharedBFL_pinsFamily_before_strips M hM hMcut hΓ (by linarith only [hη,hηγ'])
    hε (q+1) (by positivity)
  filter_upwards [hA,hD,hS,hP,eventually_ge_atTop (4:ℕ)] with N hAN hDN hSN hPN hN
  have hx4 : (4:ℝ)≤N := by exact_mod_cast hN
  have hx : (0:ℝ)<N := by linarith
  let T := physicalCompleteOffers N
  let stop (z : TrackingState) := ¬sharedBFLBeforeStrips N M γ z.index z.graph
  let n := sharedBFLH N
  let s := physicalCompleteTrackingState N
  let A (z : TrackingState) := sharedBFLQBad N M γ a z ∨ outerFamilyBad M N η z
  let D := sharedBFLDegreeBad N ηD
  let S := sharedBFLSideBad M N ηS
  let P (z : TrackingState) := sharedBFLBeforeStrips N M γ z.index z.graph ∧ sharedBFLPinsBad N M ε z
  let x : ℝ := N
  let R := x^(-(q+1))
  have hSp : trackingHit T ∅ stop (fun z => S z ∨ P z) n s≤R+R :=
    (trackingHit_or T ∅ stop S P n s).trans (add_le_add hSN hPN)
  have hDS : trackingHit T ∅ stop (fun z => D z ∨ S z ∨ P z) n s≤R+(R+R) :=
    (trackingHit_or T ∅ stop D (fun z => S z ∨ P z) n s).trans (add_le_add hDN hSp)
  change trackingHit T ∅ stop (fun z => A z ∨ D z ∨ S z ∨ P z) n s≤x^(-q)
  refine ((trackingHit_or T ∅ stop A (fun z => D z ∨ S z ∨ P z) n s).trans
    (add_le_add hAN hDS)).trans ?_
  change x^(-(q+1))+(x^(-(q+1))+(x^(-(q+1))+x^(-(q+1))))≤x^(-q)
  rw [show -(q+1)= -q + -1 by ring,Real.rpow_add hx,Real.rpow_neg_one]
  rw [show x^(-q)*x⁻¹+(x^(-q)*x⁻¹+(x^(-q)*x⁻¹+x^(-q)*x⁻¹))=(4*x⁻¹)*x^(-q) by ring]
  refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans_eq (one_mul _)
  rw [←div_eq_mul_inv]
  exact (div_le_one hx).mpr hx4

theorem sharedBFL_pin_box {N M : ℕ} {ε : ℝ} (z : TrackingState)
    (w : List LadderLetter) (t : LadderState)
    (hRun : ladderRun emptyLadder w=some t) (hBound : w.length≤3*M-1)
    (hL : LadderGood t) (hi : LadderIncomingTwo t) (hRoot : ∀ e∈t.edges,1<e.2)
    (hH : z.index≤sharedBFLH N) (hGood : ¬sharedBFLPinsBad N M ε z)
    (a b : Fin N) (pin : Fin (t.last+1)) (tip : Fin N) (hpin : 1<pin.val) :
    rootedExtCount (bflNoisePinRoster t hL a b pin tip) (bflTestEdges t) z.graph <
      bflNoisePinCap t N (N.choose 2:ℝ) ε z.index := by
  apply lt_of_not_ge
  intro hBad
  exact hGood ⟨w,(mem_bflWordBall _ _).mpr hBound,t,hRun,hi,hRoot,hH,a,b,pin,tip,hpin,hBad⟩

end JSP960.BookPrivateCavity


module

public import BookPrivateCavityBFLActualAuxGuard
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Real Asymptotics JSP960.RemovalTerminalLaw JSP960.RemovalProcess
open JSP960.BookSingleSurvival.IntegerCut
open scoped Topology

noncomputable def sharedBFLQBad (N M : ℕ) (γ a : ℝ) (s : TrackingState) : Prop :=
  s.index≤sharedBFLH N ∧
    2*((N:ℝ)^(-a)*sharedBFLζ N M γ s.index)*sharedBFLD N s.index ≤
      |3*((liveProposals (physicalCompleteOffers N) s.graph).card:ℝ)/
        ((N.choose 2:ℝ)-3*(s.index:ℝ))-sharedBFLD N s.index|

set_option maxHeartbeats 1700000 in
theorem eventually_sharedBFL_aux_before_strips
    (M : ℕ) (hM : 3≤M) (hMcut : 1/(M:ℝ)≤1/10000000000)
    {γ γ' a η : ℝ} (hΓ : γ'<γ) (ha : 0<a) (haγ : a<γ)
    (haM : a+γ<2/(M:ℝ)) (hη : 0<η) (hηγ' : η<γ')
    (hηM : η<1/(12*(M:ℝ))) (q : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      trackingHit (physicalCompleteOffers N) ∅
        (fun z => ¬sharedBFLBeforeStrips N M γ z.index z.graph)
        (fun z => sharedBFLQBad N M γ a z ∨ outerFamilyBad M N η z)
        (sharedBFLH N) (physicalCompleteTrackingState N) ≤ (N:ℝ)^(-q) := by
  let C := bflSignedWeight M 1 0
  have hC : 0≤C := by dsimp [C,bflSignedWeight]; positivity
  have hCast : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrow := hCast.eventually ((tendsto_rpow_atTop (sub_pos.mpr hΓ)).eventually_ge_atTop C)
  have hQ := eventually_bflTriangle_at_sharedIntegerCut (C:=C) ha haγ
    (show a+γ<2*(1/(M:ℝ)) by convert haM using 1; ring) hC hMcut (q+1)
  have hO := eventually_outerFamily_tail M hM hη hηγ' hηM hMcut (q+1)
  filter_upwards [hQ,hO,hGrow,eventually_ge_atTop (12:ℕ)] with N hQN hON hGrowN hN
  let x : ℝ := N
  let s := physicalCompleteTrackingState N
  let T := physicalCompleteOffers N
  let H := sharedBFLH N
  let good := sharedBFLBeforeStrips N M γ
  let stop (z : TrackingState) : Prop := ¬good z.index z.graph
  have hx : 0<x := by
    change (0:ℝ)<(N:ℝ)
    exact_mod_cast (show 0<N by omega)
  have hCδ : C*x^(-γ)≤x^(-γ') := by
    have HH := mul_le_mul_of_nonneg_right hGrowN (Real.rpow_nonneg hx.le (-γ))
    change C*x^(-γ)≤x^(γ-γ')*x^(-γ) at HH
    rw [← Real.rpow_add hx,show γ-γ'+ -γ = -γ' by ring] at HH
    exact HH
  have hQstep := hQN T stop s rfl (physicalComplete_initial_triangles N (by omega)) (by
    intro z hstop _ _
    have hG : good z.index z.graph := Classical.not_not.mp hstop
    obtain ⟨hNo,hMass,_,_,hRows⟩ := sharedBFL_state_live hN hM hMcut hG
    refine ⟨hNo,hMass,?_⟩
    intro e he
    rw [hMass]
    simpa only [sharedBFLD,sharedBFLζ,sharedBFLp,bflNoiseDensity,bflNoiseZeta,
       show -(1/2:ℝ)+1/(M:ℝ)=1/(M:ℝ)-1/2 by ring,mul_div_assoc] using hRows e he)
  have hQevt : trackingHit T ∅ stop (sharedBFLQBad N M γ a) H s≤x^(-(q+1)) := by
    unfold sharedBFLQBad
    simp only [sharedBFLH,sharedBFLD,sharedBFLζ,sharedBFLp,bflNoiseDensity,bflNoiseZeta,
      show -(1/2:ℝ)+1/(M:ℝ)=1/(M:ℝ)-1/2 by ring,mul_div_assoc] at hQstep ⊢
    exact hQstep
  have hOevt := hON good (x^(-γ')) (Real.rpow_nonneg hx.le _) le_rfl (by
    intro i G hG
    obtain ⟨hNo,hMass,hNon,hLabel,hRows⟩ := sharedBFL_state_live hN hM hMcut hG
    refine ⟨hNo,hMass,hNon,hLabel,?_⟩
    intro e he
    have hZ := (sharedBFL_zeta_bound (γ:=γ) hN hG.1 hMcut).2
    have hδ := (mul_le_mul_of_nonneg_left hZ hC).trans hCδ
    have hD0 : 0≤sharedBFLD N i := by unfold sharedBFLD; positivity
    have H := abs_le.mp ((hRows e he).trans (mul_le_mul_of_nonneg_right hδ hD0))
    have hEq : (N:ℝ)/(N.choose 2:ℝ)^2*((N.choose 2:ℝ)-3*(i:ℝ))^2=sharedBFLD N i := by
      unfold sharedBFLD sharedBFLp bflNoiseDensity
      ring
    rw [hEq]
    change (1-x^(-γ'))*sharedBFLD N i≤_ ∧ _≤(1+x^(-γ'))*sharedBFLD N i
    constructor <;> linarith only [H.1,H.2])
  change trackingHit T ∅ stop _ H s ≤ x^(-q)
  refine (trackingHit_or T ∅ stop _ _ H s).trans ((add_le_add hQevt hOevt).trans ?_)
  have hTwo : (2:ℝ)≤x := by
    change (2:ℝ)≤(N:ℝ)
    exact_mod_cast (show 2≤N by omega)
  rw [show -(q+1)= -q + -1 by ring, Real.rpow_add hx, Real.rpow_neg_one]
  have hInv : 2*x⁻¹≤1 := by
    rw [←div_eq_mul_inv]
    exact (div_le_one hx).mpr hTwo
  rw [show x^(-q)*x⁻¹+x^(-q)*x⁻¹=(2*x⁻¹)*x^(-q) by ring]
  exact (mul_le_mul_of_nonneg_right hInv (by positivity)).trans_eq (one_mul _)

end JSP960.BookPrivateCavity


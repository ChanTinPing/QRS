module

public import TerminalDegreeLateEnergyPortableOuterGuard
public import TerminalDegreeLateEnergyPortableMovingRows
@[expose] public section
namespace JSP960.BookPrivateCavity
open Filter Real Asymptotics JSP960.RemovalTerminalLaw JSP960.RemovalProcess
open JSP960.BookSingleSurvival.IntegerCut
open scoped Topology

open JSP960.BookPrivateCavity.SameM
set_option maxHeartbeats 1700000 in
theorem eventually_portable_outer_before_strips
    (M : ℕ) (hM : 3≤M) {ε : ℝ} (hε : 0≤ε) (hε1 : ε≤1/2) (hMcut : 1/(M:ℝ)≤ε)
    {γ γ' η : ℝ} (hΓ : γ'<γ) (hη : 0<η) (hηγ' : η<γ')
    (hηM : η<1/(12*(M:ℝ))) (q : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      trackingHit (physicalCompleteOffers N) ∅
        (fun z => ¬portableBFLBeforeStrips ε N M γ z.index z.graph)
        (portableOuterFamilyBad ε M N η)
        (actualCut ε N) (physicalCompleteTrackingState N) ≤ (N:ℝ)^(-q) := by
  let C := bflSignedWeight M 1 0
  have hC : 0≤C := by dsimp [C,bflSignedWeight]; positivity
  have hCast : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hGrow := hCast.eventually ((tendsto_rpow_atTop (sub_pos.mpr hΓ)).eventually_ge_atTop C)
  have hO := eventually_portable_outerFamily_tail M hM hη hηγ' hηM hε hε1 hMcut q
  filter_upwards [hO,hGrow,eventually_ge_atTop (12:ℕ)] with N hON hGrowN hN
  let x : ℝ := N
  let s := physicalCompleteTrackingState N
  let T := physicalCompleteOffers N
  let H := actualCut ε N
  let good := portableBFLBeforeStrips ε N M γ
  let stop (z : TrackingState) : Prop := ¬good z.index z.graph
  have hx : 0<x := by
    change (0:ℝ)<(N:ℝ)
    exact_mod_cast (show 0<N by omega)
  have hCδ : C*x^(-γ)≤x^(-γ') := by
    have HH := mul_le_mul_of_nonneg_right hGrowN (Real.rpow_nonneg hx.le (-γ))
    change C*x^(-γ)≤x^(γ-γ')*x^(-γ) at HH
    rw [← Real.rpow_add hx,show γ-γ'+ -γ = -γ' by ring] at HH
    exact HH
  have hOevt := hON good (x^(-γ')) (Real.rpow_nonneg hx.le _) le_rfl (by
    intro i G hG
    obtain ⟨hNo,hMass,hNon,hLabel,hRows⟩ := portableBFL_state_live hN hM hε hε1 hMcut hG
    refine ⟨hNo,hMass,hNon,hLabel,?_⟩
    intro e he
    have hZ := (portableBFL_zeta_bound (γ:=γ) hN hG.1 hε hε1 hMcut).2
    have hδ := (mul_le_mul_of_nonneg_left hZ hC).trans hCδ
    have hD0 : 0≤sharedBFLD N i := by unfold sharedBFLD; positivity
    have H := abs_le.mp ((hRows e he).trans (mul_le_mul_of_nonneg_right hδ hD0))
    have hEq : (N:ℝ)/(N.choose 2:ℝ)^2*((N.choose 2:ℝ)-3*(i:ℝ))^2=sharedBFLD N i := by
      unfold sharedBFLD sharedBFLp bflNoiseDensity
      ring
    rw [hEq]
    change (1-x^(-γ'))*sharedBFLD N i≤_ ∧ _≤(1+x^(-γ'))*sharedBFLD N i
    constructor <;> linarith only [H.1,H.2])
  exact hOevt

#print axioms eventually_portable_outer_before_strips
end JSP960.BookPrivateCavity

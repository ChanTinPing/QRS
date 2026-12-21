module

public import TrueFourCycleLongInjectiveMiddleBandNumbers
public import TrueFourCycleLongInjectiveAcceptedMiddleTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory NormedSpace JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators ENNReal
noncomputable section

def longInjective_middle_band_extend {n i q q' : ℕ} {G : Graph} {grad : Edge→ℝ}
    (B : LongInjectiveMiddleBandAt n i q G grad) (h : q≤q') :
    LongInjectiveMiddleBandAt n i q' G grad where
  D := B.D
  δ := B.δ
  ρ := B.ρ
  hLower := B.hLower
  hUpper := B.hUpper
  hD := B.hD
  hδ₀ := B.hδ₀
  hδ₁ := B.hδ₁
  hρ₀ := B.hρ₀
  hρ₁ := B.hρ₁
  hLive := B.hLive
  hGrad := B.hGrad
  hRows := B.hRows
  hRegular := by
    intro T dial hd t j hj f Z hz s hs
    exact B.hRegular dial t j (h.trans hj) f Z hz s hs
  hNamed := by
    intro T hw dial hd t j hj f b hb s hs
    exact B.hNamed dial t j (h.trans hj) f b hb s hs

theorem eventually_longInjective_actual_middle_band {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hSmallV : 5*v<longInjectiveGamma) :
    ∀ᶠ N : ℕ in atTop,∀ i : ℕ,∀ G : Graph,
      t4ActualGood N a i G → sharedBFLBeforeStrips N canonicalBFLM longInjectiveGamma i G →
      ∀ grad : Edge→ℝ,(∀ e∈G,|grad e|≤(N:ℝ)) →
      ∃ q,Nonempty (LongInjectiveMiddleBandAt N i q G grad) := by
  filter_upwards [longInjective_actual_finite_all_dials ha hv haε,
    eventually_longInjective_middle_scalar_window hv hSmallV,
    eventually_ge_atTop (12:ℕ)] with N hBand hNum hn
  intro i G hOld hSharp grad hGrad
  let h := sharedBFLD N i
  let R := degreeGateNormHorizon h
  let δ := longInjectiveDelta N i
  let X := (N:ℝ)^v
  let η := degreeGateCavityError h R (1000*X^3*δ) δ 2 X
  let ρ := 8*R/h
  let δe := (1+6*ρ)*Real.exp η-1+δ
  let ρe := ρ+δ
  have hi := hSharp.1
  obtain ⟨hh,hhN,hX,hRX,hδ,hδSmall,hInv,hSmall⟩ := hNum i hi
  have hh0 : 0<h := zero_lt_one.trans_le hh
  have hηN := degree_gate_moving_baseline_numbers hh0 (degree_gate_normal_horizon_pos h hh0).le
    (show 0≤X by positivity) (show (0:ℝ)≤2 by norm_num) hδ.le hX hRX le_rfl le_rfl le_rfl hInv hSmall
  obtain ⟨hr,_,hη0,hηCap,_,_⟩ := hηN
  have hx2 : 1≤X^2 := one_le_pow₀ hX
  have hrS : 1000*X^3*δ≤1/3200 := by
    have H := mul_le_mul_of_nonneg_right hx2 (show 0≤3200*(1000*X^3*δ) by positivity)
    nlinarith only [hSmall,H]
  have hηSmall : η≤1/100 := by
    change η≤(1000*X^3*δ)/2 at hηCap
    linarith only [hrS,hηCap]
  have hρ0 : 0≤ρ := div_nonneg (mul_nonneg (by norm_num) (degree_gate_normal_horizon_pos h hh0).le) hh0.le
  have hρSmall : ρ≤1/100 := by
    have H : 8*R/h≤8*X*δ := by
      rw [div_eq_mul_inv,←one_div]
      gcongr
    have hx3 : X≤X^3 := by nlinarith only [mul_le_mul_of_nonneg_right hx2 (show 0≤X by positivity)]
    have hMul := mul_le_mul_of_nonneg_right hx3 hδ.le
    change 8*R/h≤1/100
    nlinarith only [H,hMul,hrS]
  have hE0 : 1≤Real.exp η := Real.one_le_exp hη0
  have hE1 : Real.exp η≤100/99 := by
    refine (Real.exp_le_exp.mpr hηSmall).trans ?_
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ)≤1/100)
      (by norm_num)).trans (by norm_num)
  have hδe0 : 0≤δe := by
    unfold δe
    nlinarith only [hδ,hE0,hρ0,mul_nonneg hρ0 (Real.exp_nonneg η)]
  have hδe1 : δe≤1/2 := by
    have H := mul_le_mul (show 1+6*ρ≤106/100 by linarith only [hρSmall]) hE1
      (Real.exp_nonneg η) (by norm_num : (0:ℝ)≤106/100)
    unfold δe
    linarith only [H,hδSmall]
  have hρe0 : 0≤ρe := add_nonneg hρ0 hδ.le
  have hρe1 : 2*ρe≤1 := by unfold ρe;linarith only [hρSmall,hδSmall]
  obtain ⟨q,hDepth⟩ := hBand i G hOld hSharp X δ δ hX hRX le_rfl
    (by linarith only [hδSmall]) le_rfl hInv hδ hSmall
  let z : TrackingState := ⟨G,i,fun _=>0,fun _=>0⟩
  obtain ⟨_,hz,hzStrip⟩ := (sharedBFLBeforeStrips_iff N canonicalBFLM longInjectiveGamma z).mp hSharp
  obtain ⟨hD,hRows⟩ := longInjective_actual_raw_row_cap N hn z hi hz hzStrip
    (by linarith only [hδSmall]) hh
  have hLive := degree_gate_t4_good_nonempty N hn a ha i G hOld
  refine ⟨q,⟨⟨⌈2*h⌉₊,δe,ρe,hh,hhN,hD,hδe0,hδe1,hρe0,hρe1,hLive,hGrad,hRows,?_,?_⟩⟩⟩
  · intro T dial hd t j hj f Z hz' s hs
    exact (hDepth j hj t dial).1 f Z hz' s hs
  · intro T hw dial hd t j hj f b hb s hs
    exact (hDepth j hj t dial).2 f b hb s hs

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import TrueFourCycleFreshShortDeepPrivateRoot
public import TrueFourCyclePrefixCenterScalar
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset JSP960.TerminalDegreeAdaptive
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Topology Classical
noncomputable section

theorem off_fresh_short_deep_nominal_gradient {v : ℝ} (hv : 0<v) :
    ∀ᶠ N : ℕ in atTop,∀ i G,offDeepWheelGood N i G →
      let h := sharedBFLD N i
      let S := degreeGateNormHorizon h
      let Δ := bflSignedWeight offDeepM 1 0*sharedBFLζ N offDeepM offDeepGamma i
      let P := (N:ℝ)^v
      ∀ (X ζ : ℝ),1≤X→S≤X→P≤X→Δ≤1→Δ≤ζ→1/h≤ζ→
        3200*X^2*(1000*X^3*ζ)≤1→
      1≤h → Δ+1/h≤1/4 →
      ∀ base : Offer,∀ u w : Fin N,
        |signedGradient (signedCenter (nativePrefixGradientField N G base)
            (nativeDegreeScale N/(N:ℝ))) u w| ≤
          12^4*28040*Real.sqrt (N:ℝ)*X^3*ζ := by
  filter_upwards [off_fresh_deep_private_root_relative hv,eventually_ge_atTop (12:ℕ)]
    with N hRoot hN
  intro i G hG h S Δ P X ζ hX hSX hPX hΔ1 hΔζ hInv hSmall hh hSmall' base u w
  let p := sharedBFLp N i
  let r := degreeGateModelQ h 1
  let b := 1000*X^3*ζ
  let c := nativeDegreeScale N/(N:ℝ)
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hh0 : 0<h := by linarith
  have hEta : 0≤offDeepEta := by norm_num [offDeepEta]
  have hThin : offDeepEta≤1/2 := by norm_num [offDeepEta]
  have hMcut : 1/(offDeepM:ℝ)≤offDeepEta := by norm_num [offDeepEta,offDeepM]
  have hi : i≤JSP960.BookSingleSurvival.IntegerCut.actualCut offDeepEta N := hG.1.2.1
  have hp : 0<p := (Real.rpow_pos_of_pos hN0 _).trans_le
    (portableBFL_density_ceil hN hi hEta hThin hMcut)
  have hp1 : p≤1 := by
    have hm₀ : (0:ℝ)<(N.choose 2:ℝ) := by exact_mod_cast (Nat.choose_pos (by omega : 2≤N))
    unfold p sharedBFLp bflNoiseDensity
    apply (div_le_iff₀ hm₀).2
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hΔ : 0≤Δ := mul_nonneg (by unfold bflSignedWeight; positivity)
    (portableBFL_zeta_bound (γ:=offDeepGamma) hN hi hEta hThin hMcut).1.le
  have hζ : 0≤ζ := hΔ.trans hΔζ
  have hr : 0<r := by unfold r degreeGateModelQ; positivity
  have hrH : r*Real.sqrt h≤1 := by
    have h := degree_gate_model_q_le_inverse_sqrt hh0
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hh0)).mp (by simpa [one_div] using h)
  have hX3 : 1≤X^3 := one_le_pow₀ hX
  have hZ3 : ζ≤X^3*ζ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hX3 hζ
  have hb0 : 0≤b := by dsimp [b]; positivity
  have hb1 : b≤1 := by
    have hX2 : (1:ℝ)≤X^2 := one_le_pow₀ hX
    have hp := mul_le_mul_of_nonneg_right hX2 hb0
    change 3200 * X^2 * b ≤ 1 at hSmall
    nlinarith only [hSmall, hp]
  have hc0 : 0≤c := by unfold c nativeDegreeScale; positivity
  have hs := native_center_relative_shift_of_nominal hN0 hp hh (show h=(N:ℝ)*p^2 by rfl)
    (show 0≤(0:ℝ) by norm_num) (show |c-nativeDegreeScale N/(N:ℝ)|≤0*(nativeDegreeScale N/(N:ℝ)) by simp [c])
  change |c/r-p|≤(2*0+1/(2*h))*p at hs
  have hInv2 : 1/(2*h)≤1/h := by
    apply div_le_div_of_nonneg_left (by norm_num) hh0
    linarith
  have hShift : |c/r-p|≤b*p :=
    hs.trans (mul_le_mul_of_nonneg_right (by dsimp [b]; linarith only [hInv2,hInv,hZ3,hζ]) hp.le)
  have hQ (u w : Fin N) :
      |nativePrefixGradientField N G base u w-r*prefixAdjacency G u w|≤
        b*r*prefixAdjacency G u w := by
    by_cases hne : u=w
    · subst w; simp [nativePrefixGradientField,prefixAdjacency]
    · by_cases he : canonicalEdge u.val w.val∈G
      · have hZ := hRoot i G hG X ζ hX hSX hPX hΔ1 hΔζ hInv hSmall base
          (canonicalEdge u.val w.val) (List.mem_toFinset.mpr he)
        simpa [nativePrefixGradientField,prefixAdjacency,hne,he,r,b,mul_comm] using hZ
      · have he' : canonicalEdge (canonicalEdge u.val w.val).1 (canonicalEdge u.val w.val).2∉G := by
          simpa [canonicalEdge] using he
        simp [nativePrefixGradientField,prefixAdjacency,hne,he,degreeGatePhysicalRootPay,he']
  have hGrad := off_fresh_short_native_moving_gradient N i G hN hG _ c r b hc0 hr
    ⟨hb0,hb1⟩ hp hp1 hh hΔ hSmall' hrH hShift hQ u w
  have hLast : (14+2*p)/h≤16*ζ := by
    rw [div_eq_mul_inv,←one_div]
    exact (mul_le_mul_of_nonneg_right (by linarith only [hp1]) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hInv (by norm_num))
  refine hGrad.trans ?_
  change 12^4*Real.sqrt (N:ℝ)*(3*(3*Δ+2/h)+28*b+(14+2*p)/h)≤_
  have hB : 3*(3*Δ+2/h)+28*b+(14+2*p)/h≤28040*(X^3*ζ) := by
    dsimp [b]
    rw [show 2/h=2*(1/h) by ring]
    nlinarith only [hΔζ,hInv,hLast,hZ3,hζ]
  exact (mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq (by ring)

end
end JSP960.TrueFourCycle

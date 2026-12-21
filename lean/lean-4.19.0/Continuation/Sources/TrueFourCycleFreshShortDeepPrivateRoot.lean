module

public import TrueFourCycleFreshShortNativeMovingGradient
public import TrueFourCycleIndependentOffFreshDeepActualHostAllDials
public import TerminalDegreeNativePredictorRootCalibration
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set NormedSpace JSP960.TerminalDegreeAdaptive
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut
open scoped Topology Classical BigOperators
noncomputable section

/-- The genuine no-gate physical private payoff from the exact deep
moving host, not a finite-depth substitution nor a coarse radius.
The free scalars are only the already used native numerical budget. -/
theorem off_fresh_deep_private_root_relative {v : ℝ} (hv : 0<v) :
    ∀ᶠ N : ℕ in atTop, ∀ i G, offDeepWheelGood N i G →
      let h := sharedBFLD N i
      let S := degreeGateNormHorizon h
      let δ := bflSignedWeight offDeepM 1 0*sharedBFLζ N offDeepM offDeepGamma i
      let P := (N:ℝ)^v
      ∀ (X ζ : ℝ),1≤X→S≤X→P≤X→δ≤1→δ≤ζ→1/h≤ζ→
        3200*X^2*(1000*X^3*ζ)≤1→
      ∀ base : Offer, ∀ e∈G.toFinset,
        |degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers N) G -
          degreeGateModelQ h 1|≤degreeGateModelQ h 1*(1000*X^3*ζ) := by
  filter_upwards [degree_gate_portable_actual_prefix_semigroup (η:=offDeepEta) (a:=offDeepA)
    (v:=v) (by norm_num [offDeepA]) hv (by norm_num [offDeepEta]) (by norm_num [offDeepEta])
    (by norm_num [offDeepEta,offDeepA]) offDeepJ (by norm_num [offDeepJ])
    (by norm_num [offDeepEta,offDeepJ]),eventually_ge_atTop (12:ℕ)] with N hSem hN
  intro i G hG h S δ P X ζ hX hSX hPX hδ1 hδζ hInv hSmall base e he
  let A := physicalCompleteOffers N
  let T := liveProposals A G
  let hw : ∀ τ∈T,Eligible G τ := fun _ hq=>(Finset.mem_filter.mp hq).2
  let C := physicalCatalog G T hw
  have hR := hG.1.1
  have hStripe := hG.1.2
  have hi : i≤actualCut offDeepEta N := hStripe.1
  have hM : 3≤offDeepM := by norm_num [offDeepM]
  have hη : 0≤offDeepEta := by norm_num [offDeepEta]
  have hη1 : offDeepEta≤1/2 := by norm_num [offDeepEta]
  have hMcut : 1/(offDeepM:ℝ)≤offDeepEta := by norm_num [offDeepM,offDeepEta]
  have hEq : h=wheelCutDensity N (lowerCommonM₀ N) i := by
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  have hh : 0<h := by
    rw [hEq]
    exact (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _).trans_le
      (wheel_integerCut_corridor hN hη hη1 i hi).2.2.1
  have hδ : 0≤δ := mul_nonneg (by unfold bflSignedWeight; positivity)
    (portableBFL_zeta_bound (γ:=offDeepGamma) hN hi hη hη1 hMcut).1.le
  have hP : 0≤P := by unfold P; positivity
  have hζ : 0<ζ := (one_div_pos.mpr hh).trans_le hInv
  have hδh : δ<1 := by
    have hU : 1≤X^2 := one_le_pow₀ hX
    have h3 : 1≤X^3 := one_le_pow₀ hX
    have hMul := mul_le_mul hU h3 (show 0≤(1:ℝ) by norm_num) (by positivity : 0≤X^2)
    have hProd : ζ≤(X^2*X^3)*ζ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hMul hζ.le
    nlinarith only [hSmall,hProd,hδζ,hζ]
  have hRows : ∀ e : CutEdge G, |1-((C.offers e).card:ℝ)/h|≤δ :=
    off_portable_catalogue_normalized_row G hN hM hη hη1 hMcut hStripe
  let f : CutEdge G := ⟨e,he⟩
  have hTnon : T.Nonempty := by
    have hr := (abs_le.mp (hRows f)).2
    have hC : 0<((C.offers f).card:ℝ) := by
      by_contra! hz
      have hz' : (C.offers f).card=0 := by exact_mod_cast (le_antisymm hz (Nat.cast_nonneg _))
      rw [hz',Nat.cast_zero,zero_div,sub_zero] at hr
      linarith only [hr,hδh]
    obtain ⟨q,hq⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hC)
    exact ⟨q.val,q.property⟩
  obtain ⟨τ,hτ⟩ := hTnon
  let q : CutFace T := ⟨τ,hτ⟩
  obtain ⟨M,hMlimit⟩ := degree_gate_parameter_vector_limit C q
  have hSem' : ∀ s∈Set.Icc 0 S, ‖exp ℝ ((-s) • physicalTransition G T hw h)‖≤P := by
    intro s hs
    change s∈Set.Icc 0 (degreeGateNormHorizon h) at hs
    rw [hEq] at hs ⊢
    exact hSem i hi G hR hG.2 f s hs
  have hCount (e : CutEdge G) : (((C.offers e).card:ℝ)/h)≤2 := by
    linarith only [(abs_le.mp (hRows e)).1,hδ1]
  let R₀ := 1000*X^3*ζ
  have hLog : ∀ s₀ : ℝ, 0≤s₀ → s₀<S → ∀ s∈Set.Icc 0 s₀,∀ e : CutEdge G,
      |(C.degreeGateParameterClampedLog M h s₀ s e).v 0|≤500*X^3*ζ := by
    intro s₀ hs₀ hS₀ s hs r
    obtain ⟨hLow,hHigh,hη,hCap,hηρ,hMargin⟩ := degree_gate_moving_baseline_numbers hh
      (hs₀.trans hS₀.le) hP (show 0≤(2:ℝ) by norm_num) hδ hX hSX hPX le_rfl hδζ hInv hSmall
    have hB := degree_gate_signed_physical_baseline G T hw q M hMlimit 0 h s₀ R₀ δ 2 P
      (by norm_num) hh hs₀ hS₀ hLow hHigh hδ (by norm_num) hP
      (by simpa only [degree_gate_physical_gate_transition] using hSem') hCount hRows hηρ hη hMargin
    exact (hB.1 s hs r).trans (hCap.trans_eq (by ring))
  have hSmall' : 500*X^3*ζ≤1 := by
    have hT : 1≤X^2 := one_le_pow₀ hX
    have hB := mul_le_mul_of_nonneg_right hT (show 0≤1000*X^3*ζ by positivity)
    nlinarith only [hSmall,hB,hζ]
  obtain ⟨hND,_,hGeo⟩ := complete_accepted_geometry hR.2.1
  have hCanon (e : Edge) (he : e∈G) : canonicalEdge e.1 e.2=e := by
    cases e
    exact Prod.ext (min_eq_left (hGeo _ he).1.le) (max_eq_right (hGeo _ he).1.le)
  have hPay := degree_gate_physical_root_pay_close_of_log A G base hND hCanon h
    (500*X^3*ζ) hh hSmall' q M hMlimit
    (fun s hs e=>hLog s hs.1.le hs.2 s ⟨hs.1.le,le_rfl⟩ e) e he
  exact hPay.trans_eq (by simp only [degreeGateModelQ,mul_one,degreeGateNormHorizon]; ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

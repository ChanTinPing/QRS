module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostPhysicalNoiseBridge
public import BookPrivateCavitySameMStaticTrueDegreeGateHostMovingBaselineActual
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalJumpNumeric
public import TerminalDegreeNativeMovingStripeNoise
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Set Filter NormedSpace JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2500 in
theorem degree_gate_actual_prefix_noise_rate {a v : ℝ} (ha : 0<a) (hv : 0<v) (haε : a/4≤2*sharedCutEta) :
    ∀ᶠ N : ℕ in atTop,∀ r i : ℕ,∀ g,degreeGateStrongPrefix N r a i g→
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    let R := degreeGateNormHorizon h
    let δ := bflSignedWeight canonicalBFLM 1 0*sharedBFLζ N canonicalBFLM canonicalBFLGamma i
    let X := (N:ℝ)^v
    let D := 2200*X^3*δ
    let P := 300*X^3
    let T := liveProposals (physicalCompleteOffers N) g
    1≤X→R≤X→δ≤1→1/h≤δ→3200*X^2*(1000*X^3*δ)≤1→
    P≤h→500*X^3*δ≤1→X*R*(4*D+6/h+192*R/h)≤1/2→
    6*P^2*D+177*P^5/h≤1/2→
    ∀ base : Offer,∀ t∈T,
      (∑ e∈g.toFinset,|degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers N) (removeOffer g t)-
        degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers N) g|)
      ≤(√h)⁻¹*(Real.exp 1*(732*P^5+3)) := by
  filter_upwards [degree_gate_actual_prefix_semigroup ha hv haε,degree_gate_moving_actual_baseline ha hv haε,
    eventually_ge_atTop (12:ℕ)] with N hSem hBase hN
  intro r i g hg h R δ X D P T hX hRX hδ hInv hBall hPh hExp hSmall hSmall' base t ht
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  have hX0 : 0<X := zero_lt_one.trans_le hX
  have hX3 : X≤X^3 := by simpa only [pow_one] using pow_le_pow_right₀ hX (show 1≤3 by norm_num)
  have hXP : X≤P := by change X≤300*X^3; nlinarith only [hX3,hX0.le]
  have hP1 : 1≤P := hX.trans hXP
  have hh1 : 1≤h := hP1.trans hPh
  have hh : 0<h := zero_lt_one.trans_le hh1
  have hδ0 : 0<δ := (one_div_pos.mpr hh).trans_le hInv
  have hD0 : 0≤D := mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hX0.le 3)) hδ0.le
  let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
  let C := physicalCatalog g T hw
  have hTrue := complete_accepted_geometry hg.1.1.1.2.1
  have hCanon (e : Edge) (he : e∈g) : canonicalEdge e.1 e.2=e := by
    have he' := (hTrue.2.2 e he).1
    change (min e.1 e.2,max e.1 e.2)=e
    rw [min_eq_left he'.le,max_eq_right he'.le]
  let e₀ : CutEdge g := ⟨canonicalEdge t.a t.b, by
    apply List.mem_toFinset.mpr
    apply eligible_iff_edges.mp (hw t ht)
    change (min t.a t.b,max t.a t.b)∈t.edges
    rw [min_eq_left t.ab.le,max_eq_right t.ab.le]
    simp [Offer.edges]⟩
  have hOp (u : ℝ) (hu : u∈Set.Icc 0 R) : ‖exp ℝ ((-u) • degreeGatePhysicalC g T hw h)‖≤X := by
    unfold degreeGatePhysicalC
    rw [degree_gate_physical_gate_transition]
    exact hSem i hi g hg.1 e₀ u hu
  have hCount (e : CutEdge g) : ((C.offers e).card:ℝ)≤2*h := by
    have hRow := degree_gate_true_moving_live_rows N r i a g hg e
    change |((edgeHitChoices T e.val).card:ℝ)-h|≤δ*h at hRow
    change (((physicalCatalog g T hw).offers e).card:ℝ)≤2*h
    rw [degree_gate_physical_offers_card_exact]
    have hUpper := (abs_le.mp hRow).2
    linarith only [hUpper,mul_le_mul_of_nonneg_right hδ hh.le]
  have hSmallS (S : ℝ) (hs : S∈Set.Ioo 0 R) : X*S*(4*D+6/h+192*S/h)≤1/2 := by
    have hXR : 0≤X*R := mul_nonneg hX0.le (hs.1.le.trans hs.2.le)
    have hXS := mul_le_mul_of_nonneg_left hs.2.le hX0.le
    have hBody : 4*D+6/h+192*S/h≤4*D+6/h+192*R/h :=
      add_le_add_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2.le (by norm_num)) hh.le) _
    have hNon : 0≤4*D+6/h+192*S/h :=
      add_nonneg (add_nonneg (mul_nonneg (by norm_num) hD0) (div_nonneg (by norm_num) hh.le))
        (div_nonneg (mul_nonneg (by norm_num) hs.1.le) hh.le)
    exact (mul_le_mul hXS hBody hNon hXR).trans hSmall
  have hLimit :=
    degree_gate_physical_noise_from_normalized_baseline (physicalCompleteOffers N) g
      hTrue.1 hCanon h X D hh1 hX hD0 hRX hSmall' hOp hCount
  refine hLimit ?_ ?_ base t ht
  · intro τ M hM S hs u hu b hb
    have hBox := hBase r i g hg X δ hX hRX le_rfl hδ le_rfl hInv hBall τ M hM S hs.1.le hs.2 b hb
    refine ⟨fun e=>Real.exp_le_exp.mpr ((le_abs_self _).trans ((hBox.1 u hu e).trans hExp)),?_⟩
    intro e q hq
    have hs' := hBox.2 u hu e q hq
    exact ⟨hs'.1.2.2,hs'.2.1,hs'.2.2.1,hs'.2.2.2.1⟩
  · intro τ M hM S hs u hu b hb e
    have hBox := hBase r i g hg X δ hX hRX le_rfl hδ le_rfl hInv hBall τ M hM S hs.1.le hs.2 b hb
    have hLog := degree_gate_one_physical_noise_first_log g T hw τ M hM b h S X D hb hh hs.1.le hs.2
      hX (hs.2.le.trans hRX) hD0 hPh (hSmallS S hs)
      (fun x hx=>hOp x ⟨hx.1,hx.2.trans hs.2.le⟩) hCount
      (fun x hx j q hq=>(hBox.2 x hx j q hq).1.2.2)
      (fun x hx j q hq=>⟨(hBox.2 x hx j q hq).2.1,(hBox.2 x hx j q hq).2.2.1,
        (hBox.2 x hx j q hq).2.2.2.1⟩)
    exact hLog u hu e

set_option maxHeartbeats 2000000 in
theorem degree_gate_actual_prefix_noise_rate_from_stripe {a v : ℝ}
    (ha : 0<a) (hv : 0<v) (haε : a/4≤2*sharedCutEta) (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ N : ℕ in atTop,∀ r i : ℕ,∀ g,degreeGateStrongPrefix N r a i g→
    let h := sharedBFLD N i
    let T := liveProposals (physicalCompleteOffers N) g
    ∀ base : Offer,∀ t∈T,
      (∑ e∈g.toFinset,|degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers N) (removeOffer g t)-
        degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers N) g|)
      ≤(√h)⁻¹*(N:ℝ)^(16*v) := by
  filter_upwards [degree_gate_actual_prefix_noise_rate ha hv haε,
    native_moving_stripe_jet_feasible v hv hvε,native_moving_stripe_noise_feasible v hv hvε] with N hRate hFeas hNoise
  intro r i g hg h T base t ht
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  let X := (N:ℝ)^v
  let δ := nativeDegreeMovingStripe N i
  have hEq : wheelCutDensity N (lowerCommonM₀ N) i=h := by
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    rfl
  obtain ⟨hh,hX,hInv,_,hδ,hR,hExp,hBall,_⟩ := hFeas i hi
  obtain ⟨hPh,hSmall,hJump,hBig⟩ := hNoise i hi
  have hδ0 : 0≤δ := (one_div_pos.mpr (zero_lt_one.trans_le (show 1≤h from hh))).le.trans hInv
  have hEXP : 500*X^3*δ≤1 := by
    have h₀ : 0≤X^3*δ := mul_nonneg (pow_nonneg (zero_le_one.trans (show 1≤X from hX)) _) hδ0
    have h₁ : 2200*X^3*δ≤1 := hExp
    nlinarith only [h₀,h₁]
  have hR' : degreeGateNormHorizon (wheelCutDensity N (lowerCommonM₀ N) i)≤X := by rw [hEq]; exact hR
  have hInv' : 1/wheelCutDensity N (lowerCommonM₀ N) i≤δ := by rw [hEq]; exact hInv
  have hPh' : 300*X^3≤wheelCutDensity N (lowerCommonM₀ N) i := by rw [hEq]; exact hPh
  have hSmall' : X*degreeGateNormHorizon (wheelCutDensity N (lowerCommonM₀ N) i)*
      (4*(2200*X^3*δ)+6/wheelCutDensity N (lowerCommonM₀ N) i+
        192*degreeGateNormHorizon (wheelCutDensity N (lowerCommonM₀ N) i)/wheelCutDensity N (lowerCommonM₀ N) i)≤1/2 := by
    rw [hEq]
    exact hSmall
  have hJump' : 6*(300*X^3)^2*(2200*X^3*δ)+177*(300*X^3)^5/wheelCutDensity N (lowerCommonM₀ N) i≤1/2 := by
    rw [hEq]
    exact hJump
  have hStep := hRate r i g hg hX hR' hδ hInv' hBall hPh' hEXP hSmall' hJump' base t ht
  rw [hEq] at hStep
  exact hStep.trans (mul_le_mul_of_nonneg_left hBig (inv_nonneg.mpr (Real.sqrt_nonneg h)))

#print axioms degree_gate_actual_prefix_noise_rate_from_stripe

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy


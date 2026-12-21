module

public import BookPrivateCavitySameMStaticTrueDegreeNativeCarrier
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset JSP960.CriticalQuery.FixedSample JSP960.CodegreeMomentAssembly
open scoped Classical Topology
noncomputable section

theorem degree_energy_prob_three_gate {X : Type*} (D : OutcomeLaw X)
    (p b₁ b₂ b₃ : X→Bool)
    (h : ∀ x∈D.outcomes,b₁ x=false→b₂ x=false→b₃ x=false→p x=false) :
    prob D p ≤ prob D b₁+prob D b₂+prob D b₃ := by
  unfold prob
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have hn := D.weight_nonneg x hx
  simp only [←mul_add]
  apply mul_le_mul_of_nonneg_left _ hn
  cases h1 : b₁ x <;> cases h2 : b₂ x <;> cases h3 : b₃ x <;>
    cases hp : p x <;> try simp [bit,h1,h2,h3,hp]
  all_goals first | exact Bool.noConfusion (hp.symm.trans (h x hx h1 h2 h3)) | norm_num

theorem degree_energy_bias_rate_eventual (ε : ℝ)
    (hε : ε<degreeEnergySpectralExponent) (hε' : ε<1/2) :
    ∀ᶠ n : ℕ in atTop,
      8*(n:ℝ)^(ε-degreeEnergySpectralExponent)+106*(n:ℝ)^(ε-1/2)+184*(n:ℝ)^(-1/2:ℝ)<1/8192 := by
  have hCast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have h1 : Tendsto (fun n : ℕ=>8*(n:ℝ)^(ε-degreeEnergySpectralExponent)) atTop (𝓝 0) := by
    have H := ((tendsto_rpow_neg_atTop (sub_pos.mpr hε)).comp hCast).const_mul (8:ℝ)
    simpa [neg_sub] using H
  have h2 : Tendsto (fun n : ℕ=>106*(n:ℝ)^(ε-1/2)) atTop (𝓝 0) := by
    have H := ((tendsto_rpow_neg_atTop (sub_pos.mpr hε')).comp hCast).const_mul (106:ℝ)
    simpa [neg_sub] using H
  have h3 : Tendsto (fun n : ℕ=>184*(n:ℝ)^(-1/2:ℝ)) atTop (𝓝 0) := by
    have H := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp hCast).const_mul (184:ℝ)
    simpa [neg_div] using H
  have H := (h1.add h2).add h3
  exact H.eventually_lt_const (by norm_num)

theorem degree_energy_bias_from_true_energy {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (ε : ℝ) (hε : ε<degreeEnergySpectralExponent) (hε' : ε<1/2)
    (hU : Tendsto (fun i=>prob (t4RankN (Fintype.card (W i)+2)) (degreeEnergyCarrierBad (W i) ε))
      atTop (𝓝 0)) :
    Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i)) (fun G=>c4BiasWindowBad G.1)) atTop (𝓝 0) := by
  let N (i : ℕ) := Fintype.card (W i)+2
  have hN : Tendsto N atTop atTop := (tendsto_add_atTop_nat 2).comp hInf
  have hn : ∀ᶠ i in atTop,6≤N i := hN.eventually (eventually_ge_atTop _)
  have hD := hN.eventually (degree_energy_native_window_tail 1 (by norm_num))
  have hS := hN.eventually degree_energy_native_spectral_tail
  have hR := hN.eventually (degree_energy_bias_rate_eventual ε hε hε')
  have hUpper : ∀ᶠ i in atTop,
      weightedTest (actualPhysicalStaticMass (W i)) (fun G=>c4BiasWindowBad G.1) ≤
      2*(N i:ℝ)^(-1:ℝ)+7*forestTerminalHoleConstant*(N i:ℝ)^(-forestTerminalHoleBeta)+
        prob (t4RankN (N i)) (degreeEnergyCarrierBad (W i) ε) := by
    filter_upwards [hn,hD,hS,hR] with i hi hD hS hR
    unfold actualPhysicalStaticMass actualStaticRankPush
    rw [weightedTest_pushforward_finite,t4_weightedTest_fullWeight]
    have H := degree_energy_prob_three_gate (t4RankN (N i))
      (fun r=>c4BiasWindowBad (physicalStaticRankCarrier (W i) r).1)
      (degreeEnergyNativeWindowBad (N i)) (degreeEnergyNativeSpectralBad (N i))
      (degreeEnergyCarrierBad (W i) ε)
      (fun r _ h₁ h₂ h₃=>degree_energy_carrier_bias_good (W i) r ε hi h₁ h₂ h₃
        (by simpa only [N,Nat.cast_add,Nat.cast_ofNat] using hR))
    change prob (t4RankN (N i)) (fun r=>c4BiasWindowBad (physicalStaticRankCarrier (W i) r).1)≤_
    linarith only [H,hD,hS]
  have hCast := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hN
  have hD0 : Tendsto (fun i=>2*(N i:ℝ)^(-1:ℝ)) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1)).comp hCast).const_mul (2:ℝ))
  have hS0 : Tendsto (fun i=>7*forestTerminalHoleConstant*(N i:ℝ)^(-forestTerminalHoleBeta)) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop forest_terminal_hole_beta_pos).comp hCast).const_mul
      (7*forestTerminalHoleConstant))
  have hSum : Tendsto (fun i=>2*(N i:ℝ)^(-1:ℝ)+7*forestTerminalHoleConstant*(N i:ℝ)^(-forestTerminalHoleBeta)+
        prob (t4RankN (N i)) (degreeEnergyCarrierBad (W i) ε)) atTop (𝓝 0) := by
    simpa using ((hD0.add hS0).add hU)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum ?_ hUpper
  exact Eventually.of_forall (fun i=>sum_nonneg (fun G _=>by
    unfold weightedTest at *; split <;> simp [actualPhysicalStaticMass_nonneg]))

theorem actual_static_sameM_TV_of_true_energy_and_true_C4
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (ε : ℝ) (hε : ε<degreeEnergySpectralExponent) (hε' : ε<1/2)
    (hU : Tendsto (fun i=>prob (t4RankN (Fintype.card (W i)+2)) (degreeEnergyCarrierBad (W i) ε))
      atTop (𝓝 0))
    (hC4 : Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i))
      (within (fun G=>physicalCenteredC4Ratio G.1) (8/3) (1/4))) atTop (𝓝 1)) :
    ∀ᶠ i in atTop,(999/1000:ℝ)≤nativeSameMTV (W i) :=
  actual_static_sameM_TV_of_centered_C4_and_degree_energy hInf hC4
    (degree_energy_bias_from_true_energy hInf ε hε hε' hU)

#print axioms actual_static_sameM_TV_of_true_energy_and_true_C4
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

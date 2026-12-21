module

public import TerminalDegreeLateEnergyRawC4ObservedIdentity
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.CodegreeMomentAssembly JSP960.TerminalDegreeAdaptive Reservoir
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open Filter Finset JSP960.CriticalQuery.FixedSample JSP960.BookPrivateCavity.SameM
open scoped BigOperators Topology Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem rawC4_signed_degree_term_power (A : V→V→Bool) (h0 : ∀ a,A a a=false)
    (hS : ∀ a b,A a b=A b a) (hN : 3≤Fintype.card V) (ε γ : ℝ) :
    let n := (Fintype.card V:ℝ)
    let p := observedDensity A
    let D := (n-1)*p
    let d := Real.sqrt n
    0≤p → p≤2*n^(-1/2:ℝ) →
      degreeEnergy A≤d^3*n^ε →
      forestSpectralOpOK univ (staticBoolSimpleGraph A hS h0) ((d*n^(-γ))^2) →
      |p*degreeQuad A D/2|/n^(3/2:ℝ)≤n^(ε-γ) := by
  intro n p D d hp0 hp hU hSpec
  have hN' : (3:ℝ)≤n := by dsimp [n]; exact_mod_cast hN
  have hn : 0<n := by linarith
  have hd0 : 0<d := Real.sqrt_pos.mpr hn
  have hd3 : d^3=n^(3/2:ℝ) := by
    dsimp [d]
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul hn.le]
    norm_num
  let L := d*n^(-γ)
  have hL : 0≤L := by dsimp [L]; positivity
  have hC : (∑ x,degreeDelta A D x)=0 := by
    have H := native_observed_degree_mean_eq A (by omega : 2≤Fintype.card V)
    change D=(∑ x,observedDegree A x)/n at H
    have H' := (eq_div_iff hn.ne').mp H
    unfold degreeDelta
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,←H']
    change D*n-n*D=0
    ring
  have hS' := degree_gate_spectral_on_energy A hS h0 (by omega : 2≤Fintype.card V) _ hSpec
  change (∑ v,(centeredDegreeApply A p D v)^2)≤L^2*degreeEnergy A at hS'
  simp_rw [centeredDegreeApply_eq A p D hC] at hS'
  have hQuad := degreeQuad_spectral A D L hS hL hS'
  change |degreeQuad A D|≤L*degreeEnergy A at hQuad
  have hp' : p≤2*d⁻¹ := by
    rw [show (-1/2:ℝ)=-(1/2) by ring,Real.rpow_neg hn.le,←Real.sqrt_eq_rpow] at hp
    exact hp
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,abs_of_nonneg hp0,←hd3]
  have hB : |degreeQuad A D|≤L*(d^3*n^ε) := hQuad.trans (mul_le_mul_of_nonneg_left hU hL)
  apply (div_le_iff₀ (pow_pos hd0 3)).mpr
  calc
    _ ≤ ((2*d⁻¹)*(L*(d^3*n^ε)))/2 :=
      div_le_div_of_nonneg_right (mul_le_mul hp' hB (abs_nonneg _) (by positivity)) (by norm_num)
    _ = n^(ε-γ)*d^3 := by
      dsimp [L]
      rw [show ε-γ=-γ+ε by ring,Real.rpow_add hn]
      field_simp
      ring

def rawC4DegreeTermAtBad {V : Type*} [Fintype V] [DecidableEq V] (tol : ℝ) (A : V→V→Bool) : Bool :=
  let n := (Fintype.card V:ℝ)
  let p := observedDensity A
  let D := (n-1)*p
  decide (tol≤|p*degreeQuad A D/2|/n^(3/2:ℝ))

theorem raw_C4_degree_term_true_window (V : Type*) [Fintype V] [DecidableEq V]
    (r : ActualRank (physicalCompleteOffers (Fintype.card V+2))) (tol : ℝ)
    (hn : 6≤Fintype.card V+2)
    (hD : degreeEnergyNativeWindowBad (Fintype.card V+2) r=false)
    (hOp : degreeEnergyNativeSpectralBad (Fintype.card V+2) r=false)
    (hU : degreeEnergyCarrierBad V lateDegreeThinDelta r=false)
    (hRate : ((Fintype.card V+2:ℕ):ℝ)^(lateDegreeThinDelta-degreeEnergySpectralExponent)<tol) :
    rawC4DegreeTermAtBad tol (physicalStaticRankCarrier V r).1=false := by
  let G := physicalStaticRankCarrier V r
  let N := Fintype.card V+2
  have hCard : Fintype.card (V⊕Bool)=N := by simp [N,Fintype.card_sum]
  have hH : forestSpectralOpOK univ (terminalSampleHost N r)
      ((Real.sqrt (N:ℝ)*(N:ℝ)^(-degreeEnergySpectralExponent))^2) :=
    not_not.mp (of_decide_eq_false hOp)
  rw [degree_energy_terminal_host_eq N r] at hH
  have hSpec := (physicalStaticRankCarrier_spectral_relabel V r _).mpr hH
  have hRows := degree_energy_carrier_window V r hD
  have hScale := degree_gate_centeredC4Capacity_bound G.1 (hCard.symm ▸ hn) hRows
  have H := rawC4_signed_degree_term_power G.1 G.2.2.1 G.2.1 (hCard.symm ▸ (show 3≤N by omega))
    lateDegreeThinDelta degreeEnergySpectralExponent hScale.1 hScale.2.1
    (by rw [hCard]; exact le_of_not_gt (of_decide_eq_false hU)) (by rw [hCard]; exact hSpec)
  have h : (Fintype.card (V⊕Bool):ℝ)^(lateDegreeThinDelta-degreeEnergySpectralExponent)<tol := by rwa [hCard]
  exact decide_eq_false (not_le.mpr (H.trans_lt h))

theorem true_raw_C4_degree_term_vanishes
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop) (tol : ℝ) (htol : 0<tol) :
    Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i))
      (fun G=>rawC4DegreeTermAtBad tol G.1)) atTop (𝓝 0) := by
  let N (i : ℕ) := Fintype.card (W i)+2
  have hN : Tendsto N atTop atTop := (tendsto_add_atTop_nat 2).comp hInf
  have hn : ∀ᶠ i in atTop,6≤N i := hN.eventually (eventually_ge_atTop _)
  have hD := hN.eventually (degree_energy_native_window_tail 1 (by norm_num))
  have hS := hN.eventually degree_energy_native_spectral_tail
  have hU := degree_energy_exact_thin_rank_tail hInf
  have hε : 0<degreeEnergySpectralExponent-lateDegreeThinDelta := by
    norm_num [lateDegreeThinDelta,degreeEnergySpectralExponent,forestTerminalHoleBeta,
      t4SingleRateExponent,t4FixedRateA,canonicalBFLGamma,canonicalBFLM]
  have hCast := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hN
  have hR := ((tendsto_rpow_neg_atTop hε).comp hCast).eventually_lt_const htol
  have hUpper : ∀ᶠ i in atTop,
      weightedTest (actualPhysicalStaticMass (W i)) (fun G=>rawC4DegreeTermAtBad tol G.1) ≤
      2*(N i:ℝ)^(-1:ℝ)+7*forestTerminalHoleConstant*(N i:ℝ)^(-forestTerminalHoleBeta)+
        prob (t4RankN (N i)) (degreeEnergyCarrierBad (W i) lateDegreeThinDelta) := by
    filter_upwards [hn,hD,hS,hR] with i hi hD hS hR
    unfold actualPhysicalStaticMass actualStaticRankPush
    rw [weightedTest_pushforward_finite,t4_weightedTest_fullWeight]
    have H := degree_energy_prob_three_gate (t4RankN (N i))
      (fun r=>rawC4DegreeTermAtBad tol (physicalStaticRankCarrier (W i) r).1)
      (degreeEnergyNativeWindowBad (N i)) (degreeEnergyNativeSpectralBad (N i))
      (degreeEnergyCarrierBad (W i) lateDegreeThinDelta)
      (fun r _ h₁ h₂ h₃=>raw_C4_degree_term_true_window (W i) r tol hi h₁ h₂ h₃
        (by simpa only [neg_sub,N,Function.comp_apply] using hR))
    change prob (t4RankN (N i)) (fun r=>rawC4DegreeTermAtBad tol (physicalStaticRankCarrier (W i) r).1)≤_
    linarith only [H,hD,hS]
  have hD0 : Tendsto (fun i=>2*(N i:ℝ)^(-1:ℝ)) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1)).comp hCast).const_mul (2:ℝ))
  have hS0 : Tendsto (fun i=>7*forestTerminalHoleConstant*(N i:ℝ)^(-forestTerminalHoleBeta)) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop forest_terminal_hole_beta_pos).comp hCast).const_mul
      (7*forestTerminalHoleConstant))
  have hSum : Tendsto (fun i=>2*(N i:ℝ)^(-1:ℝ)+7*forestTerminalHoleConstant*(N i:ℝ)^(-forestTerminalHoleBeta)+
        prob (t4RankN (N i)) (degreeEnergyCarrierBad (W i) lateDegreeThinDelta)) atTop (𝓝 0) := by
    simpa using ((hD0.add hS0).add hU)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum ?_ hUpper
  exact Eventually.of_forall (fun i=>sum_nonneg (fun G _=>by
    unfold weightedTest at *; split <;> simp [actualPhysicalStaticMass_nonneg]))

#print axioms rawC4_signed_degree_term_power
#print axioms true_raw_C4_degree_term_vanishes
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

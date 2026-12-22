module

public import TerminalDegreeLateEnergyThinSameMPrefixOneSided
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CriticalQuery.FixedSample
open JSP960.BookSingleSurvival.GlobalRankLaw JSP960.BookSingleSurvival.PrefixMixture
open JSP960.TerminalDegreeAdaptive Reservoir
open scoped BigOperators Topology Classical
noncomputable section

def c4BiasAtBad {V : Type*} [Fintype V] [DecidableEq V] (ρ : ℝ) (A : V→V→Bool) : Bool :=
  decide (¬(0<physicalC4BridgeScale A ∧
    |physicalC4BridgeBias A|<ρ*physicalC4BridgeScale A))

theorem degree_gate_C4_bias_window_of_energy_radius {V : Type*} [Fintype V] [DecidableEq V]
    (A : V→V→Bool) (hZ : ∀ v,A v v=false) (hS : ∀ u v,A u v=A v u) (hT : noTriple A)
    (hn : 6≤Fintype.card V) (Δ ε γ ρ : ℝ) (hγ : 0≤γ) (hρ : 0<ρ)
    (h : let n : ℝ := Fintype.card V
      let d := Real.sqrt n
      let p := observedDensity A
      let D := (n-1)*p
      1≤D ∧ d/2≤D ∧ 0≤p ∧ p≤1 ∧ D*p≤16 ∧ D≤2*d ∧ Δ≤2*d ∧
      (∀ u,observedDegree A u≤Δ) ∧ degreeEnergy A≤d^3*n^ε ∧
      (∑ u,(centeredDegreeApply A p D u)^2)≤(d*n^(-γ))^2*degreeEnergy A)
    (hRate : let n : ℝ := Fintype.card V
      8*n^(ε-γ)+106*n^(ε-1/2)+184*n^(-1/2:ℝ)<ρ/1024) :
    c4BiasAtBad ρ A=false := by
  obtain ⟨hD,hMin,hp0,hp1,hK,hD4,hΔ,hd,hU,hOp⟩ := h
  have hScale := degree_gate_C4_bridge_scale_lower A hn hMin hp0
  have hErr := degree_energy_bias_power_bound A hZ hS hT (by omega : 2≤Fintype.card V) Δ ε γ hγ
    ⟨hD,hp0,hp1,hK,hD4,hΔ,hd,hU,hOp⟩
  let d := Real.sqrt (Fintype.card V:ℝ)
  have hd0 : 0<d := Real.sqrt_pos.mpr (by exact_mod_cast (show 0<Fintype.card V by omega))
  have hB : |physicalC4BridgeBias A|<ρ*(d^5/1024) := by
    have hR := hErr.trans_lt hRate
    have hU := (div_lt_iff₀ (pow_pos hd0 5)).mp hR
    convert hU using 1; ring
  unfold c4BiasAtBad
  simp only [decide_eq_false_iff_not,not_not]
  constructor
  · exact (by positivity : 0<d^5/1024).trans_le hScale
  · exact hB.trans_le (mul_le_mul_of_nonneg_left hScale hρ.le)

theorem degree_gate_C4_window_of_natural_inputs_radius {V : Type*} [Fintype V] [DecidableEq V]
    (A : V→V→Bool) (hz : ∀ v,A v v=false) (hs : ∀ u v,A u v=A v u) (hT : noTriple A)
    (hn : 6≤Fintype.card V) (ε γ ρ : ℝ) (hγ : 0≤γ) (hρ : 0<ρ)
    (hd : let d := Real.sqrt (Fintype.card V:ℝ)
      ∀ v,(7/10:ℝ)*d≤observedDegree A v ∧ observedDegree A v≤(143/200:ℝ)*d)
    (hU : degreeEnergy A≤(Real.sqrt (Fintype.card V:ℝ))^3*(Fintype.card V:ℝ)^ε)
    (hSpec : forestSpectralOpOK univ (staticBoolSimpleGraph A hs hz)
      ((Real.sqrt (Fintype.card V:ℝ)*(Fintype.card V:ℝ)^(-γ))^2))
    (hRate : let n : ℝ := Fintype.card V
      8*n^(ε-γ)+106*n^(ε-1/2)+184*n^(-1/2:ℝ)<ρ/1024) :
    c4BiasAtBad ρ A=false := by
  let n : ℝ := Fintype.card V
  let d := Real.sqrt n
  let p := observedDensity A
  let D := (n-1)*p
  let Δ := (143/200:ℝ)*d
  have hN : (6:ℝ)≤n := by dsimp [n]; exact_mod_cast hn
  have hn0 : 0<n := by linarith
  have hD2 : d^2=n := Real.sq_sqrt hn0.le
  have hd2 : 2≤d := (Real.le_sqrt (by norm_num : 0≤(2:ℝ)) hn0.le).mpr (by linarith)
  have hsum := observedDegree_centered_zero A (by omega : 2≤Fintype.card V)
  have hsum' : (∑ u,observedDegree A u)=n*D := by
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sub_eq_zero] at hsum
    exact hsum
  have hLo : (7/10:ℝ)*d≤D := by
    have H := sum_le_sum (s:=(univ : Finset V)) fun x _=>(hd x).1
    rw [hsum',sum_const,card_univ,nsmul_eq_mul] at H
    exact (mul_le_mul_iff_right₀ hn0).mp H
  have hHi : D≤Δ := by
    have H := sum_le_sum (s:=(univ : Finset V)) fun x _=>(hd x).2
    rw [hsum',sum_const,card_univ,nsmul_eq_mul] at H
    exact (mul_le_mul_iff_right₀ hn0).mp H
  have hRel : p=D/(n-1) := by
    apply (eq_div_iff (by linarith : n-1≠0)).mpr
    dsimp only [D]
    ring
  have hP : 0≤p := by rw [hRel]; exact div_nonneg (by linarith) (by linarith)
  have hp1 : p≤1 := by
    rw [hRel]
    apply (div_le_iff₀ (by linarith : 0<n-1)).mpr
    dsimp only [Δ] at hHi
    nlinarith only [hHi,hD2,hd2,mul_nonneg (show 0≤d by linarith) (show 0≤d-2 by linarith)]
  have hK : D*p≤16 := by
    rw [hRel,←mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0<n-1)).mpr
    have hi : D≤d := by dsimp only [Δ] at hHi; linarith
    have H := pow_le_pow_left₀ (show 0≤D by linarith) hi 2
    rw [hD2] at H
    nlinarith only [H,hN]
  apply degree_gate_C4_bias_window_of_energy_radius A hz hs hT hn Δ ε γ ρ hγ hρ _ hRate
  have hd1 : 1≤D := by linarith only [hLo,hd2]
  have hdLo : d/2≤D := by linarith only [hLo,hd2]
  have hDelta : Δ≤2*d := by dsimp only [Δ]; linarith only [hd2]
  exact ⟨hd1,hdLo,hP,hp1,hK,hHi.trans hDelta,hDelta,
    fun v=>(hd v).2,hU,degree_gate_spectral_on_energy A hs hz (by omega) _ hSpec⟩

theorem degree_energy_carrier_bias_good_radius (V : Type*) [Fintype V] [DecidableEq V]
    (r : ActualRank (physicalCompleteOffers (Fintype.card V+2))) (ε ρ : ℝ) (hρ : 0<ρ)
    (hn : 6≤Fintype.card V+2)
    (hD : degreeEnergyNativeWindowBad (Fintype.card V+2) r=false)
    (hOp : degreeEnergyNativeSpectralBad (Fintype.card V+2) r=false)
    (hU : degreeEnergyCarrierBad V ε r=false)
    (hRate : let n : ℝ := Fintype.card V+2
      8*n^(ε-degreeEnergySpectralExponent)+106*n^(ε-1/2)+184*n^(-1/2:ℝ)<ρ/1024) :
    c4BiasAtBad ρ (physicalStaticRankCarrier V r).1=false := by
  let G := physicalStaticRankCarrier V r
  let N := Fintype.card V+2
  have hCard : Fintype.card (V⊕Bool)=N := by simp [N,Fintype.card_sum]
  have hH : forestSpectralOpOK univ (terminalSampleHost N r)
      ((Real.sqrt (N:ℝ)*(N:ℝ)^(-degreeEnergySpectralExponent))^2) := by
    have H := of_decide_eq_false hOp
    exact not_not.mp H
  rw [degree_energy_terminal_host_eq N r] at hH
  have hSpec := (physicalStaticRankCarrier_spectral_relabel V r _).mpr hH
  have hNo : noTriple G.1 := by
    intro x y z hxy hyz hzx
    exact G.2.2.2.1 x y z hxy ((G.2.1 x z).trans hzx) hyz
  apply degree_gate_C4_window_of_natural_inputs_radius G.1 G.2.2.1 G.2.1 hNo
    (hCard.symm ▸ hn) ε degreeEnergySpectralExponent ρ degree_energy_spectral_exponent_pos.le hρ
    (degree_energy_carrier_window V r hD)
  · rw [hCard]
    exact le_of_not_gt (of_decide_eq_false hU)
  · rw [hCard]
    exact hSpec
  · simpa only [hCard,N,Nat.cast_add,Nat.cast_ofNat] using hRate

theorem degree_energy_bias_rate_eventual_radius (ε ρ : ℝ) (hρ : 0<ρ)
    (hε : ε<degreeEnergySpectralExponent) (hε' : ε<1/2) :
    ∀ᶠ n : ℕ in atTop,
      8*(n:ℝ)^(ε-degreeEnergySpectralExponent)+106*(n:ℝ)^(ε-1/2)+184*(n:ℝ)^(-1/2:ℝ)<ρ/1024 := by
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
  simp only [add_zero] at H
  exact H.eventually_lt_const (show (0:ℝ)<ρ/1024 by positivity)

theorem degree_energy_bias_from_true_energy_radius {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (ε ρ : ℝ) (hρ : 0<ρ) (hε : ε<degreeEnergySpectralExponent) (hε' : ε<1/2)
    (hU : Tendsto (fun i=>prob (t4RankN (Fintype.card (W i)+2)) (degreeEnergyCarrierBad (W i) ε))
      atTop (𝓝 0)) :
    Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i)) (fun G=>c4BiasAtBad ρ G.1)) atTop (𝓝 0) := by
  let N (i : ℕ) := Fintype.card (W i)+2
  have hN : Tendsto N atTop atTop := (tendsto_add_atTop_nat 2).comp hInf
  have hn : ∀ᶠ i in atTop,6≤N i := hN.eventually (eventually_ge_atTop _)
  have hD := hN.eventually (degree_energy_native_window_tail 1 (by norm_num))
  have hS := hN.eventually degree_energy_native_spectral_tail
  have hR := hN.eventually (degree_energy_bias_rate_eventual_radius ε ρ hρ hε hε')
  have hUpper : ∀ᶠ i in atTop,
      weightedTest (actualPhysicalStaticMass (W i)) (fun G=>c4BiasAtBad ρ G.1) ≤
      2*(N i:ℝ)^(-1:ℝ)+7*forestTerminalHoleConstant*(N i:ℝ)^(-forestTerminalHoleBeta)+
        prob (t4RankN (N i)) (degreeEnergyCarrierBad (W i) ε) := by
    filter_upwards [hn,hD,hS,hR] with i hi hD hS hR
    unfold actualPhysicalStaticMass actualStaticRankPush
    rw [weightedTest_pushforward_finite,t4_weightedTest_fullWeight]
    have H := degree_energy_prob_three_gate (t4RankN (N i))
      (fun r=>c4BiasAtBad ρ (physicalStaticRankCarrier (W i) r).1)
      (degreeEnergyNativeWindowBad (N i)) (degreeEnergyNativeSpectralBad (N i))
      (degreeEnergyCarrierBad (W i) ε)
      (fun r _ h₁ h₂ h₃=>degree_energy_carrier_bias_good_radius (W i) r ε ρ hρ hi h₁ h₂ h₃
        (by simpa only [N,Nat.cast_add,Nat.cast_ofNat] using hR))
    change prob (t4RankN (N i)) (fun r=>c4BiasAtBad ρ (physicalStaticRankCarrier (W i) r).1)≤_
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


#print axioms degree_energy_bias_from_true_energy_radius
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

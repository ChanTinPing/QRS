module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostGeneratorFromData
public import BookPrivateCavitySameMStaticTrueDegreeGateHostFinalRawReduction
public import TerminalDegreeNativeLateRawKnobs
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Set Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.GlobalRankLaw JSP960.CodegreeMomentAssembly
open JSP960.CriticalQuery JSP960.CriticalQuery.FixedSample
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 1350000 in
theorem degree_gate_proved_actual_pointwise_raw_rate {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v) (hvε : v≤canonicalBFLGamma/10000) (r : ℕ) :
    degreeGatePointwiseRawRate a (1000*v) r := by
  unfold degreeGatePointwiseRawRate
  filter_upwards [degree_gate_actual_moving_data ha hv haε hvε,native_moving_stripe_jet_feasible v hv hvε,
    native_moving_stripe_noise_feasible v hv hvε,native_actual_late_raw_knobs r v hv,
    eventually_ge_atTop (12:ℕ)] with N hData hFeas hNoise hKnob hN
  intro i hi g hg base e he
  let h := sharedBFLD N i
  let ζ := nativeDegreeMovingStripe N i
  let X := (N:ℝ)^v
  let P := 10000*X^4
  let K := nativeLateRawKnob r X
  let T := liveProposals (physicalCompleteOffers N) g
  let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
  let C := physicalCatalog g T hw
  let H := degreeGateNormHorizon h
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hX : 1≤X := Real.one_le_rpow hN1 hv.le
  have hP : 1≤P := by dsimp [P]; linarith only [one_le_pow₀ hX (n:=4)]
  have hP0 : 0≤P := zero_le_one.trans hP
  obtain ⟨hh,_,_,hζL,hζU,hR,_,_,_⟩ := hFeas i hi.le
  obtain ⟨hMh,hSmall,_,_⟩ := hNoise i hi.le
  obtain ⟨hK,hKr,hPx,hKP,hKQ,hKC,hKF2,hKZ,hKD,hKX,hSize⟩ := hKnob i hi.le
  change 60000*P^6≤K at hKP
  change nativeThirdJetC P≤K at hKC
  have hPx' : ((r+4:ℕ):ℝ)≤2*√h := by simpa only [Nat.cast_add,Nat.cast_ofNat] using hPx
  have hKr' : 16*(1+((r+4:ℕ):ℝ))≤K^2 := by
    push_cast
    linarith only [hKr]
  have hh0 : 0<h := zero_lt_one.trans_le hh
  have hK1 : 1≤K := by linarith
  have hk : 0≤K := zero_le_one.trans hK1
  have hz : 0≤ζ := (one_div_nonneg.mpr (Real.sqrt_nonneg _)).trans hζL
  obtain ⟨M,d⟩ := hData r i g hg
  have hG := complete_accepted_geometry hg.1.1.1.2.1
  have heG : e∈g := List.mem_toFinset.mp he
  have heL := hG.2.2 e heG
  have hec : canonicalEdge e.1 e.2=e := by
    change (min e.1 e.2,max e.1 e.2)=e
    rw [min_eq_left heL.1.le,max_eq_right heL.1.le]
  have heN : e∈physicalCompleteGraph N := Finset.mem_toList.mpr (mem_physicalCompleteEdges.mpr heL)
  let f : CutEdge g := ⟨e,he⟩
  by_cases ht : i<nativeDegreeGridEarly N
  · rw [ite_eq_left ht,mul_one]
    have hU := degree_gate_native_unsigned_from_physical_profiles N g base e heG hec heN hG.1 h P (nativeThirdJetC P)
      hh0 hP0 (by unfold nativeThirdJetC nativeThirdJetQ; positivity) M d.lim (d.rows f).2
    have hRaw : |degreeGatePhysicalRawDrift N g base e|≤
        (√h)⁻¹*(Real.exp 1*(nativeThirdJetC P+P^2+4*P))/2 := by
      apply hU
      intro s hs b hb
      let hs' : s∈Set.Ico 0 H := ⟨hs.1.le,hs.2⟩
      have hJ := degree_gate_moving_second_profile_of_data g T hw M h X P ζ d hh hX hR hz
        hSmall hMh le_rfl s hs' b hb
      exact ⟨fun τ=>⟨(d.base s hs' s ⟨hs.1.le,le_rfl⟩ b hb τ).1 f,(hJ.1 τ f).1⟩,hJ.2 f⟩
    have hpK : P≤K := by
      have h6 : P≤P^6 := by simpa using (pow_le_pow_right₀ hP (show (1:ℕ)≤6 by decide))
      nlinarith only [h6,hKP,pow_nonneg hP0 6]
    have hPow (j : ℕ) (hj : j≤11) : K^j≤K^11 := pow_le_pow_right₀ hK1 hj
    have hB : nativeThirdJetC P+P^2+4*P≤3300*K^11 := by
      have H := pow_le_pow_left₀ hP0 hpK 2
      nlinarith only [hKC,hpK,H,hPow 2 (by decide),show K≤K^11 by simpa using hPow 1 (by decide),pow_nonneg hk 11]
    have hB' := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB (Real.exp_nonneg _)) (by norm_num : (0:ℝ)≤2)).trans hSize
    refine hRaw.trans ?_
    calc
      _=(√h)⁻¹*(Real.exp 1*(nativeThirdJetC P+P^2+4*P)/2) := by ring
      _≤_ := (mul_le_mul_of_nonneg_left hB' (by positivity)).trans_eq (by ring)
  · rw [ite_eq_right ht]
    have hTriple : ¬degreeGateTripleLarge N r g := fun h=>hg.2 (Or.inr ⟨le_of_not_gt ht,h⟩)
    have hRoot := degree_gate_moving_late_endpoint_of_data N r g T hw hG.2.2 hTriple M h X P K ζ d hh hX hR hζL
      hζU hSmall hMh le_rfl hPx' hK hKr' hKP hKQ hKC hKF2 hKZ hKD hKX f
    let B := Real.exp 1*(3300*K^11*ζ)
    have hB0 : 0≤B := by dsimp [B]; positivity
    have hRaw := degree_gate_actual_raw_from_native_endpoint N g base e heG hec heN hG.1 h B hh0 hB0 M d.lim hRoot
    have hq : Real.exp (-H)=degreeGateModelQ h 1 := by unfold H degreeGateNormHorizon degreeGateModelQ; rw [mul_one]
    have hR : Real.exp (-H)≤(√h)⁻¹ := by rw [hq]; exact degree_gate_model_q_le_inverse_sqrt hh0
    refine hRaw.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hR hB0) (by norm_num : (0:ℝ)≤2)).trans ?_)
    calc
      _=(√h)⁻¹*((Real.exp 1*(3300*K^11)/2)*ζ) := by dsimp [B]; ring
      _≤_ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSize hz) (by positivity)).trans_eq (by ring)

theorem degree_gate_proved_actual_tuned_energy {a v : ℝ}
    (ha : 0<a) (haγ : a<canonicalBFLGamma) (hv : 0<v) (hvγ : v≤canonicalBFLGamma/1000000)
    (base : Offer) :
    Tendsto (fun n : ℕ=>prob (nativeRankSampleLaw n) (nativeTunedEnergyBad (159/200) n))
      atTop (𝓝 0) :=
  degree_gate_finish_actual_tuned_energy_from_pointwise_raw ha haγ hv hvγ
    (degree_gate_proved_actual_pointwise_raw_rate ha
      (by
        have h : canonicalBFLGamma≤2*sharedCutEta := by norm_num [canonicalBFLGamma,canonicalBFLM,sharedCutEta]
        linarith only [ha,haγ,h])
      hv (hvγ.trans (by norm_num [canonicalBFLGamma,canonicalBFLM]))) base

#print axioms degree_gate_proved_actual_tuned_energy

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

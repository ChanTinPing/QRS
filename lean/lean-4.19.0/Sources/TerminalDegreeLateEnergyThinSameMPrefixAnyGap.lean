module

public import TerminalDegreeLateEnergyThinSameMBiasAny
public import TerminalDegreeLateEnergyPortableT4NativeColorAny
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CriticalQuery.FixedSample
open JSP960.BookSingleSurvival.GlobalRankLaw JSP960.BookSingleSurvival.PrefixMixture
open scoped BigOperators Topology Classical
noncomputable section

open JSP960.TerminalDegreeAdaptive Reservoir
def nativeRankC4Delta (δ : ℝ) (n : ℕ) (r : ActualRank (physicalCompleteOffers n)) : Bool :=
  decide ((2+δ/2:ℝ)<nativeTerminalEmpiricalC4Ratio n
      (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r))

theorem physical_rank_C4_delta (δ : ℝ) (W : Type*) [Fintype W] [DecidableEq W] :
    let n := Fintype.card W+2
    weightedTest (actualPhysicalStaticMass W)
      (fun G=>decide ((2+δ/2:ℝ)<physicalCenteredC4Ratio G.1)) =
    prob (t4RankN n) (nativeRankC4Delta δ n) := by
  classical
  intro n
  unfold actualPhysicalStaticMass actualStaticRankPush
  rw [weightedTest_pushforward_finite,t4_weightedTest_fullWeight]
  apply congrArg (prob (t4RankN n))
  funext r
  unfold nativeRankC4Delta
  rw [physical_rank_carrier_C4_ratio]

theorem nativeSameM_overlap_le_C4_delta (δ : ℝ) (hδ : 0<δ) (W : Type*) [Fintype W] [DecidableEq W] :
    let P := actualPhysicalStaticMass W
    let R := fun G : StaticParityGraphType W ((Fintype.card W+1)%2) =>
       decide ((2+δ/2:ℝ)<physicalCenteredC4Ratio G.1)
    weightedTest (staticCommonMass P) (fun _=>true) ≤
      weightedTest P (fun G=> !R G)+
        weightedTest (staticCommonMass P) (fun G=>c4ColorAtBad (δ/8) G.1)+
        weightedTest P (fun G=>c4BiasAtBad (δ/8) G.1) := by
  classical
  intro P R
  have hR (G) (hc : c4ColorAtBad (δ/8) G.1=false) (hb : c4BiasAtBad (δ/8) G.1=false) : R G=false := by
    have hc' : 0<physicalC4BridgeScale G.1 ∧
        |physicalFullColor G.1-2*physicalC4BridgeScale G.1|<(δ/8)*physicalC4BridgeScale G.1 := by
      simpa [c4ColorAtBad] using hc
    have hb' : 0<physicalC4BridgeScale G.1 ∧
        |physicalC4BridgeBias G.1|<(δ/8)*physicalC4BridgeScale G.1 := by
      simpa [c4BiasAtBad] using hb
    have h := (physical_C4_two_error G.1 hc'.1).trans_lt
      ((div_lt_iff₀ hc'.1).mpr (by linarith only [hc'.2,hb'.2] :
        |physicalFullColor G.1-2*physicalC4BridgeScale G.1|+|physicalC4BridgeBias G.1|<
          (δ/4)*physicalC4BridgeScale G.1))
    exact decide_eq_false (by linarith only [(abs_lt.mp h).2,hδ])
  unfold weightedTest
  dsimp only
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro G _
  let p := P G
  let c := staticCommonMass P G
  have hp : 0≤p := actualPhysicalStaticMass_nonneg W G
  have hc : 0≤c := le_min hp (uniformMatchingSection_nonneg staticGraphEdgeCount P
    (actualPhysicalStaticMass_nonneg W) _)
  have hcp : c≤p := min_le_left _ _
  change c ≤ (if !R G then p else 0)+(if c4ColorAtBad (δ/8) G.1 then c else 0)+(if c4BiasAtBad (δ/8) G.1 then p else 0)
  cases h1 : R G <;> cases h2 : c4ColorAtBad (δ/8) G.1 <;> cases h3 : c4BiasAtBad (δ/8) G.1 <;>
    simp <;> try linarith
  have hh := hR G h2 h3
  simp [h1] at hh

theorem actual_static_sameM_TV_one_of_true_C4_delta
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (δ : ℝ) (hδ : 0<δ)
    (hTrue : Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i))
        (fun G=>decide ((2+δ/2:ℝ)<physicalCenteredC4Ratio G.1))) atTop (𝓝 1)) :
    Tendsto (fun i=>nativeSameMTV (W i)) atTop (𝓝 1) := by
  classical
  have hColor := actual_static_arbitrary_radius_color_limit hInf
    (actual_static_global_gate_of_native_degree hInf actual_native_degree_cap_tendsto) (δ/8) (by positivity)
  have hBias := degree_energy_bias_from_true_energy_radius hInf lateDegreeThinDelta (δ/8) (by positivity)
    (by norm_num [lateDegreeThinDelta,degreeEnergySpectralExponent,forestTerminalHoleBeta,
      t4SingleRateExponent,t4FixedRateA,canonicalBFLGamma,canonicalBFLM])
    (by norm_num [lateDegreeThinDelta]) (degree_energy_exact_thin_rank_tail hInf)
  have h := ((hTrue.const_sub (1:ℝ)).add hColor).add hBias
  simp only [sub_self,add_zero] at h
  have hRes : Tendsto (fun i=>weightedTest (staticCommonMass (actualPhysicalStaticMass (W i))) (fun _=>true))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    · filter_upwards with i
      unfold weightedTest
      simp only [ite_true]
      exact Finset.sum_nonneg (fun G _=>le_min (actualPhysicalStaticMass_nonneg (W i) G)
        (uniformMatchingSection_nonneg staticGraphEdgeCount _ (actualPhysicalStaticMass_nonneg (W i)) _))
    · filter_upwards with i
      have hh := nativeSameM_overlap_le_C4_delta δ hδ (W i)
      dsimp only at hh
      rw [weightedTest_complement_law _ (actualPhysicalStaticMass_total (W i))] at hh
      exact hh
  simpa only [nativeSameMTV_eq_common,sub_zero] using hRes.const_sub (1:ℝ)

theorem native_C4_prefix_delta_to_terminal (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) (W : Type*) [Fintype W] [DecidableEq W]
    (r : ActualRank (physicalCompleteOffers (Fintype.card W+2))) :
    let n := Fintype.card W+2
    let p := observedDensity (nativeC4ObservedRoot n r)
    let q := nativeC4PrefixPredictedDensity n r
    6≤n → degreeEnergyNativeWindowBad n r=false →
    |p-q|<(δ/100000000:ℝ)/(n:ℝ) →
    |nativeC4OriginalLateNoise n q r|<(δ/100000000:ℝ)*(n:ℝ)^(3/2:ℝ) →
    (2+δ:ℝ)≤nativeC4PrefixSuffixMeanRatio n r →
    nativeRankC4Delta δ n r=true := by
  intro n p q hn hD hP hNoise hMean
  let A := nativeC4ObservedRoot n r
  let X := (n:ℝ)^(3/2:ℝ)
  let S := signedC4 (centeredAdjacency A p)
  let T := signedC4 (centeredAdjacency A q)
  let M := nativeTerminalC4Mean n (physicalCompleteOffers n)
    (host (physicalCompleteGraph n) (nativeC4OriginalPrefix n r)) q
  let c := centeredC4Capacity A
  let b := nativeC4DensityCapacity n q
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hX : 0<X := Real.rpow_pos_of_pos hn0 _
  obtain ⟨hp0,hpU,hCap⟩ := native_C4_carrier_scale_good W hn r hD
  change X/4096≤c at hCap
  have hc0 : 0<c := (div_pos hX (by norm_num)).trans_le hCap
  obtain ⟨⟨hq0,hqU⟩,hScore⟩ := native_C4_prefix_pointwise_center_change W r hn hD
    (show (δ/100000000:ℝ)≤1 by linarith only [hδ,hδ1]) hP
  have hShift : |c-b|≤51*(δ/100000000:ℝ)*X := by
    have hp3 : p≤3*(n:ℝ)^(-1/2:ℝ) := hpU.trans (by
      linarith only [Real.rpow_nonneg hn0.le (-1/2:ℝ)])
    have he : c=nativeC4DensityCapacity n p := by
      unfold c centeredC4Capacity nativeC4DensityCapacity
      simp [p,A]
    rw [he]
    exact c4_density_capacity_Lipschitz n hn p q (δ/100000000:ℝ) hp0 hq0 hp3 hqU
      (by linarith only [hδ,hδ1]) hP.le
  have hb0 : 0<b := by
    have hh := (abs_le.mp hShift).2
    have h := mul_le_mul_of_nonneg_right hδ1 hX.le
    nlinarith only [hh,hCap,hX,h]
  have hM : (2+δ:ℝ)*b≤M := (le_div_iff₀ hb0).mp hMean
  have hT : |T-M|<(δ/100000000:ℝ)*X := hNoise
  have hS : |S-T|<32*(δ/100000000:ℝ)*X := hScore
  have hCb : c-b≤51*(δ/100000000)*X := (abs_le.mp hShift).2
  have hT' := (abs_lt.mp hT).1
  have hS' := (abs_lt.mp hS).1
  have hLoss := mul_le_mul_of_nonneg_left hCb (show 0≤2+δ by linarith)
  have hLoss' := mul_le_mul_of_nonneg_right (show 2+δ≤3 by linarith)
    (show 0≤51*(δ/100000000)*X by positivity)
  have hProduct := mul_le_mul_of_nonneg_left hCap (show 0≤δ by positivity)
  have hXδ : 0<δ*X := mul_pos hδ hX
  have hFinal : (2+δ/2:ℝ)*c<S := by
    nlinarith only [hM,hLoss,hLoss',hT',hS',hProduct,hXδ]
  apply decide_eq_true
  change (2+δ/2:ℝ)<S/c
  exact (lt_div_iff₀ hc0).mpr hFinal

theorem actual_static_sameM_TV_one_of_prefix_delta_C4
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1)
    (hMean : Tendsto (fun n=>prob (t4RankN n) (fun r=>
      decide (nativeC4PrefixSuffixMeanRatio n r<(2+δ:ℝ)))) atTop (𝓝 0)) :
    Tendsto (fun i=>nativeSameMTV (W i)) atTop (𝓝 1) := by
  classical
  let N (i : ℕ) := Fintype.card (W i)+2
  let L (n : ℕ) := 5*((n:ℝ)^(-1:ℝ)+(n:ℝ)^(-1/100:ℝ)/((δ/100000000:ℝ)/2560)^2)
  have hE : 0<(δ/100000000:ℝ) := by linarith only [hδ,hδ1]
  have hN : Tendsto N atTop atTop := (tendsto_add_atTop_nat 2).comp hInf
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hPower := ((tendsto_rpow_atTop (show (0:ℝ)<1/200 by norm_num)).comp hCast).eventually_ge_atTop (3:ℝ)
  have hWide : ∀ᶠ n : ℕ in atTop,3*(n:ℝ)^(-1/2:ℝ)≤(n:ℝ)^(-99/200:ℝ) := by
    filter_upwards [hPower,eventually_ge_atTop (6:ℕ)] with n hP h6
    have h0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    change 3 ≤ (n:ℝ)^(1/200:ℝ) at hP
    have h := mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg h0.le (-1/2:ℝ))
    rw [←Real.rpow_add h0] at h
    convert h using 2; norm_num
  have hL : Tendsto L atTop (𝓝 0) := by
    dsimp [L]
    have h1 := (tendsto_rpow_neg_atTop (show (0:ℝ)<1 by norm_num)).comp hCast
    have h2 := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/100 by norm_num)).comp hCast).div_const (((δ/100000000:ℝ)/2560)^2)
    simpa only [zero_div,add_zero,mul_zero,Function.comp_def,show -(1/100:ℝ)=-1/100 by ring]
      using (h1.add h2).const_mul (5:ℝ)
  let d (n : ℕ) (r : ActualRank (physicalCompleteOffers n)) :=
    (δ/100000000:ℝ)/(n:ℝ)≤|observedDensity (nativeC4ObservedRoot n r)-nativeC4PrefixPredictedDensity n r|
  let m (n : ℕ) (r : ActualRank (physicalCompleteOffers n)) :=
    nativeC4PrefixSuffixMeanRatio n r<(2+δ:ℝ)
  let e (i : ℕ) := 2*(N i:ℝ)^(-1:ℝ)+L (N i)+
    prob (t4RankN (N i)) (fun r=>decide (d (N i) r))+
    prob (t4RankN (N i)) (fun r=>decide (m (N i) r))
  have hE0 : Tendsto e atTop (𝓝 0) := by
    have h1 := (((tendsto_rpow_neg_atTop (show (0:ℝ)<1 by norm_num)).comp hCast).comp hN).const_mul 2
    have hD := (native_C4_density_prediction_tail (δ/100000000:ℝ) hE).comp hN
    simpa [e,d,m] using ((h1.add (hL.comp hN)).add hD).add (hMean.comp hN)
  let good (i : ℕ) := prob (t4RankN (N i)) (nativeRankC4Delta δ (N i))
  have hFail : ∀ᶠ i in atTop,prob (t4RankN (N i)) (fun r=> !nativeRankC4Delta δ (N i) r)≤e i := by
    filter_upwards [hN.eventually hWide,hN.eventually (eventually_ge_atTop (6:ℕ)),
      hN.eventually (degree_energy_native_window_tail 1 (by norm_num)),
      hN.eventually (actual_C4_noise_uniform_center (δ/100000000:ℝ) hE)] with i hWide hn hD hNoise
    let n := N i
    let b (r : ActualRank (physicalCompleteOffers n)) :=
      0≤nativeC4PrefixPredictedDensity n r ∧ nativeC4PrefixPredictedDensity n r≤(n:ℝ)^(-99/200:ℝ) ∧
        (δ/100000000:ℝ)*(n:ℝ)^(3/2:ℝ)≤|nativeC4OriginalLateNoise n (nativeC4PrefixPredictedDensity n r) r|
    let f (j : Fin 4) : ActualRank (physicalCompleteOffers n)→Prop :=
      ![fun r=>degreeEnergyNativeWindowBad n r=true,b,d n,m n] j
    have hNoise' : prob (t4RankN n) (fun r=>decide (b r))≤L n := hNoise (nativeC4PrefixPredictedDensity n)
    have hIncl (r : ActualRank (physicalCompleteOffers n)) (hBad : nativeRankC4Delta δ n r=false) : ∃ j,f j r := by
      by_contra h
      have h0 : degreeEnergyNativeWindowBad n r=false := by
        cases H : degreeEnergyNativeWindowBad n r
        · rfl
        · exact (h ⟨0,H⟩).elim
      have h1 : |observedDensity (nativeC4ObservedRoot n r)-nativeC4PrefixPredictedDensity n r|<(δ/100000000:ℝ)/(n:ℝ) :=
        lt_of_not_ge (fun H=>h ⟨2,H⟩)
      have h2 := (native_C4_prefix_pointwise_center_change (W i) r hn h0
        (show (δ/100000000:ℝ)≤1 by linarith only [hδ,hδ1]) h1).1
      have h3 : |nativeC4OriginalLateNoise n (nativeC4PrefixPredictedDensity n r) r|<(δ/100000000:ℝ)*(n:ℝ)^(3/2:ℝ) :=
        lt_of_not_ge (fun H=>h ⟨1,h2.1,h2.2.trans hWide,H⟩)
      have h4 : (2+δ:ℝ)≤nativeC4PrefixSuffixMeanRatio n r := le_of_not_gt (fun H=>h ⟨3,H⟩)
      have hGood := native_C4_prefix_delta_to_terminal δ hδ hδ1 (W i) r hn h0 h1 h3 h4
      change nativeRankC4Delta δ n r=true at hGood
      simp [hBad] at hGood
    change prob (t4RankN n) (fun r=> !nativeRankC4Delta δ n r)≤e i
    have hComp : prob (t4RankN n) (fun r=> !nativeRankC4Delta δ n r)≤
        prob (t4RankN n) (fun r=>@decide (∃ j,f j r) Fintype.decidableExistsFintype) := by
      unfold prob
      apply sum_le_sum
      intro r hr
      refine mul_le_mul_of_nonneg_left ?_ ((t4RankN n).weight_nonneg r hr)
      cases hg : nativeRankC4Delta δ n r
      · simp [bit,hg,hIncl r hg]
      · simp [bit,hg]; split <;> norm_num
    have h := hComp.trans (t4_prob_finite_exists _ f)
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ] at h
    simp [f] at h
    exact h.trans (by dsimp only [e,n,b] at hNoise' ⊢; linarith only [hD,hNoise'])
  have hGood0 : Tendsto good atTop (𝓝 1) := by
    have hUp : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hLow := hE0.const_sub (1:ℝ)
    rw [sub_zero] at hLow
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow hUp
    · filter_upwards [hFail] with i h
      have H := actual_gate_probability_complement (t4RankN (N i)) (nativeRankC4Delta δ (N i))
      dsimp [good]; linarith
    · apply Eventually.of_forall
      intro i
      have H := actual_gate_probability_complement (t4RankN (N i)) (nativeRankC4Delta δ (N i))
      have h0 : 0≤prob (t4RankN (N i)) (fun r=> !nativeRankC4Delta δ (N i) r) := by
        apply sum_nonneg; intro r hr
        exact mul_nonneg ((t4RankN (N i)).weight_nonneg r hr) (by unfold bit; split <;> norm_num)
      dsimp [good]; linarith
  exact actual_static_sameM_TV_one_of_true_C4_delta hInf δ hδ (hGood0.congr (fun i=>(physical_rank_C4_delta δ (W i)).symm))



#print axioms actual_static_sameM_TV_one_of_prefix_delta_C4
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

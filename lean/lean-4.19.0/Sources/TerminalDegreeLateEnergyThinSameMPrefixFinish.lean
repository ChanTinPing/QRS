module

public import TerminalDegreeLateEnergyThinSameMPrefixCapacity
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CriticalQuery.FixedSample
open JSP960.BookSingleSurvival.GlobalRankLaw JSP960.BookSingleSurvival.PrefixMixture
open scoped BigOperators Topology Classical
noncomputable section

def nativeC4PrefixSuffixMeanRatio (n : ℕ) (r : ActualRank (physicalCompleteOffers n)) : ℝ :=
  nativeTerminalC4Mean n (physicalCompleteOffers n)
    (host (physicalCompleteGraph n) (nativeC4OriginalPrefix n r)) (nativeC4PrefixPredictedDensity n r) /
  nativeC4DensityCapacity n (nativeC4PrefixPredictedDensity n r)

abbrev c4PrefixErr : ℝ := 1/10000000000

theorem native_C4_prefix_good_to_terminal (W : Type*) [Fintype W] [DecidableEq W]
    (r : ActualRank (physicalCompleteOffers (Fintype.card W+2))) :
    let n := Fintype.card W+2
    let p := observedDensity (nativeC4ObservedRoot n r)
    let q := nativeC4PrefixPredictedDensity n r
    6≤n → degreeEnergyNativeWindowBad n r=false →
    |p-q|<c4PrefixErr/(n:ℝ) →
    |nativeC4OriginalLateNoise n q r|<c4PrefixErr*(n:ℝ)^(3/2:ℝ) →
    |nativeC4PrefixSuffixMeanRatio n r-8/3|<1/16 →
    nativeRankC4Window n r=true := by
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
    (show c4PrefixErr≤1 by norm_num [c4PrefixErr]) hP
  have hShift : |c-b|≤51*c4PrefixErr*X := by
    have hp3 : p≤3*(n:ℝ)^(-1/2:ℝ) := hpU.trans (by
      linarith only [Real.rpow_nonneg hn0.le (-1/2:ℝ)])
    have he : c=nativeC4DensityCapacity n p := by
      unfold c centeredC4Capacity nativeC4DensityCapacity
      simp [p,A]
    rw [he]
    exact c4_density_capacity_Lipschitz n hn p q c4PrefixErr hp0 hq0 hp3 hqU
      (by norm_num [c4PrefixErr]) hP.le
  have hb0 : 0<b := by
    have hh := (abs_le.mp hShift).2
    norm_num [c4PrefixErr] at hh
    linarith only [hh,hCap,hX]
  have hb2 : b≤2*c := by
    have hh := (abs_le.mp hShift).1
    norm_num [c4PrefixErr] at hh
    linarith only [hh,hCap,hc0]
  have hM : |M-(8/3:ℝ)*b|<b/16 := by
    change |M/b-8/3|<1/16 at hMean
    have h := mul_lt_mul_of_pos_right hMean hb0
    rw [←abs_of_pos hb0,←abs_mul,abs_of_pos hb0] at h
    have he : (M/b-8/3)*b=M-(8/3:ℝ)*b := by field_simp
    rw [he] at h
    linarith only [h]
  have hT : |T-M|<c4PrefixErr*X := hNoise
  have hS : |S-T|<32*c4PrefixErr*X := hScore
  have hR : |(8/3:ℝ)*(b-c)|≤(8/3:ℝ)*(51*c4PrefixErr*X) := by
    rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(8/3:ℝ)),abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hShift (by norm_num)
  have h := (abs_add_le ((S-T)+(T-M)+(M-(8/3:ℝ)*b)) ((8/3:ℝ)*(b-c))).trans
    (add_le_add_left ((abs_add_le ((S-T)+(T-M)) (M-(8/3:ℝ)*b)).trans
      (add_le_add_left (abs_add_le (S-T) (T-M)) _)) _)
  have hFinal : |S-(8/3:ℝ)*c|<c/4 := by
    rw [show (S-T)+(T-M)+(M-(8/3:ℝ)*b)+(8/3:ℝ)*(b-c)=S-(8/3:ℝ)*c by ring] at h
    unfold c4PrefixErr at hT hS hR
    linarith only [h,hT,hS,hM,hR,hCap,hb2,hX]
  apply decide_eq_true
  change |S/c-8/3|<1/4
  rw [show S/c-8/3=(S-(8/3:ℝ)*c)/c by field_simp,abs_div,abs_of_pos hc0]
  exact (div_lt_iff₀ hc0).mpr (by linarith only [hFinal])

theorem actual_static_sameM_TV_one_of_prefix_measurable_suffix_mean
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (hMean : Tendsto (fun n=>prob (t4RankN n) (fun r=>
      decide ((1/16:ℝ)≤|nativeC4PrefixSuffixMeanRatio n r-8/3|))) atTop (𝓝 0)) :
    Tendsto (fun i=>nativeSameMTV (W i)) atTop (𝓝 1) := by
  classical
  let N (i : ℕ) := Fintype.card (W i)+2
  let L (n : ℕ) := 5*((n:ℝ)^(-1:ℝ)+(n:ℝ)^(-1/100:ℝ)/(c4PrefixErr/2560)^2)
  have hE : 0<c4PrefixErr := by norm_num [c4PrefixErr]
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
    have h2 := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/100 by norm_num)).comp hCast).div_const ((c4PrefixErr/2560)^2)
    simpa only [zero_div,add_zero,mul_zero,Function.comp_def,show -(1/100:ℝ)=-1/100 by ring]
      using (h1.add h2).const_mul (5:ℝ)
  let d (n : ℕ) (r : ActualRank (physicalCompleteOffers n)) :=
    c4PrefixErr/(n:ℝ)≤|observedDensity (nativeC4ObservedRoot n r)-nativeC4PrefixPredictedDensity n r|
  let m (n : ℕ) (r : ActualRank (physicalCompleteOffers n)) :=
    (1/16:ℝ)≤|nativeC4PrefixSuffixMeanRatio n r-8/3|
  let e (i : ℕ) := 2*(N i:ℝ)^(-1:ℝ)+L (N i)+
    prob (t4RankN (N i)) (fun r=>decide (d (N i) r))+
    prob (t4RankN (N i)) (fun r=>decide (m (N i) r))
  have hE0 : Tendsto e atTop (𝓝 0) := by
    have h1 := (((tendsto_rpow_neg_atTop (show (0:ℝ)<1 by norm_num)).comp hCast).comp hN).const_mul 2
    have hD := (native_C4_density_prediction_tail c4PrefixErr hE).comp hN
    simpa [e,d,m] using ((h1.add (hL.comp hN)).add hD).add (hMean.comp hN)
  let good (i : ℕ) := prob (t4RankN (N i)) (nativeRankC4Window (N i))
  have hFail : ∀ᶠ i in atTop,prob (t4RankN (N i)) (fun r=> !nativeRankC4Window (N i) r)≤e i := by
    filter_upwards [hN.eventually hWide,hN.eventually (eventually_ge_atTop (6:ℕ)),
      hN.eventually (degree_energy_native_window_tail 1 (by norm_num)),
      hN.eventually (actual_C4_noise_uniform_center c4PrefixErr hE)] with i hWide hn hD hNoise
    let n := N i
    let b (r : ActualRank (physicalCompleteOffers n)) :=
      0≤nativeC4PrefixPredictedDensity n r ∧ nativeC4PrefixPredictedDensity n r≤(n:ℝ)^(-99/200:ℝ) ∧
        c4PrefixErr*(n:ℝ)^(3/2:ℝ)≤|nativeC4OriginalLateNoise n (nativeC4PrefixPredictedDensity n r) r|
    let f (j : Fin 4) : ActualRank (physicalCompleteOffers n)→Prop :=
      ![fun r=>degreeEnergyNativeWindowBad n r=true,b,d n,m n] j
    have hNoise' : prob (t4RankN n) (fun r=>decide (b r))≤L n := hNoise (nativeC4PrefixPredictedDensity n)
    have hIncl (r : ActualRank (physicalCompleteOffers n)) (hBad : nativeRankC4Window n r=false) : ∃ j,f j r := by
      by_contra h
      have h0 : degreeEnergyNativeWindowBad n r=false := by
        cases H : degreeEnergyNativeWindowBad n r
        · rfl
        · exact (h ⟨0,H⟩).elim
      have h1 : |observedDensity (nativeC4ObservedRoot n r)-nativeC4PrefixPredictedDensity n r|<c4PrefixErr/(n:ℝ) :=
        lt_of_not_ge (fun H=>h ⟨2,H⟩)
      have h2 := (native_C4_prefix_pointwise_center_change (W i) r hn h0
        (show c4PrefixErr≤1 by norm_num [c4PrefixErr]) h1).1
      have h3 : |nativeC4OriginalLateNoise n (nativeC4PrefixPredictedDensity n r) r|<c4PrefixErr*(n:ℝ)^(3/2:ℝ) :=
        lt_of_not_ge (fun H=>h ⟨1,h2.1,h2.2.trans hWide,H⟩)
      have h4 : |nativeC4PrefixSuffixMeanRatio n r-8/3|<1/16 := lt_of_not_ge (fun H=>h ⟨3,H⟩)
      have hGood := native_C4_prefix_good_to_terminal (W i) r hn h0 h1 h3 h4
      change nativeRankC4Window n r=true at hGood
      simp [hBad] at hGood
    change prob (t4RankN n) (fun r=> !nativeRankC4Window n r)≤e i
    have hComp : prob (t4RankN n) (fun r=> !nativeRankC4Window n r)≤
        prob (t4RankN n) (fun r=>@decide (∃ j,f j r) Fintype.decidableExistsFintype) := by
      unfold prob
      apply sum_le_sum
      intro r hr
      refine mul_le_mul_of_nonneg_left ?_ ((t4RankN n).weight_nonneg r hr)
      cases hg : nativeRankC4Window n r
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
      have H := actual_gate_probability_complement (t4RankN (N i)) (nativeRankC4Window (N i))
      dsimp [good]; linarith
    · apply Eventually.of_forall
      intro i
      have H := actual_gate_probability_complement (t4RankN (N i)) (nativeRankC4Window (N i))
      have h0 : 0≤prob (t4RankN (N i)) (fun r=> !nativeRankC4Window (N i) r) := by
        apply sum_nonneg; intro r hr
        exact mul_nonneg ((t4RankN (N i)).weight_nonneg r hr) (by unfold bit; split <;> norm_num)
      dsimp [good]; linarith
  exact actual_static_sameM_TV_one_of_true_C4 hInf (hGood0.congr (fun i=>(physical_rank_C4_window (W i)).symm))

#print axioms native_C4_prefix_good_to_terminal
#print axioms actual_static_sameM_TV_one_of_prefix_measurable_suffix_mean
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

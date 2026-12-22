module

public import TerminalDegreeLateEnergyThinSameMPrefixFinish
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CriticalQuery.FixedSample
open JSP960.BookSingleSurvival.GlobalRankLaw JSP960.BookSingleSurvival.PrefixMixture
open scoped BigOperators Topology Classical
noncomputable section

/-- Absolute error in the signed four-cycle ratio, centred at the realised edge density. -/
def nativeRankC4Error (n : ℕ) (r : ActualRank (physicalCompleteOffers n)) : ℝ :=
  |nativeTerminalEmpiricalC4Ratio n
    (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r)-8/3|

/-- Transfer the two-sided forecast-centred conditional mean window to the empirical terminal ratio. -/
theorem native_C4_prefix_window_to_terminal (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1) (W : Type*) [Fintype W] [DecidableEq W]
    (r : ActualRank (physicalCompleteOffers (Fintype.card W+2))) :
    let n := Fintype.card W+2
    let p := observedDensity (nativeC4ObservedRoot n r)
    let q := nativeC4PrefixPredictedDensity n r
    6≤n → degreeEnergyNativeWindowBad n r=false →
    |p-q|<(δ/100000000:ℝ)/(n:ℝ) →
    |nativeC4OriginalLateNoise n q r|<(δ/100000000:ℝ)*(n:ℝ)^(3/2:ℝ) →
    |nativeC4PrefixSuffixMeanRatio n r-8/3|<δ/4 →
    nativeRankC4Error n r<δ := by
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
    (show (δ/100000000:ℝ)≤1 by linarith only [hδ1]) hP
  have hShift : |c-b|≤51*(δ/100000000:ℝ)*X := by
    have hp3 : p≤3*(n:ℝ)^(-1/2:ℝ) := hpU.trans (by
      linarith only [Real.rpow_nonneg hn0.le (-1/2:ℝ)])
    have he : c=nativeC4DensityCapacity n p := by
      unfold c centeredC4Capacity nativeC4DensityCapacity
      simp [p,A]
    rw [he]
    exact c4_density_capacity_Lipschitz n hn p q (δ/100000000:ℝ) hp0 hq0 hp3 hqU
      (by positivity) hP.le
  have hb0 : 0<b := by
    have hh := (abs_le.mp hShift).2
    have hdX := mul_le_mul_of_nonneg_right hδ1 hX.le
    nlinarith only [hh,hCap,hX,hdX]
  have hb2 : b≤2*c := by
    have hh := (abs_le.mp hShift).1
    have hdX := mul_le_mul_of_nonneg_right hδ1 hX.le
    nlinarith only [hh,hCap,hc0,hdX]
  have hM : |M-(8/3:ℝ)*b|<(δ/4)*b := by
    change |M/b-8/3|<δ/4 at hMean
    have h := mul_lt_mul_of_pos_right hMean hb0
    rw [←abs_of_pos hb0,←abs_mul,abs_of_pos hb0] at h
    have he : (M/b-8/3)*b=M-(8/3:ℝ)*b := by field_simp
    rw [he] at h
    linarith only [h]
  have hT : |T-M|<(δ/100000000:ℝ)*X := hNoise
  have hS : |S-T|<32*(δ/100000000:ℝ)*X := hScore
  have hR : |(8/3:ℝ)*(b-c)|≤(8/3:ℝ)*(51*(δ/100000000:ℝ)*X) := by
    rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(8/3:ℝ)),abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hShift (by norm_num)
  have h := (abs_add_le ((S-T)+(T-M)+(M-(8/3:ℝ)*b)) ((8/3:ℝ)*(b-c))).trans
    (add_le_add_left ((abs_add_le ((S-T)+(T-M)) (M-(8/3:ℝ)*b)).trans
      (add_le_add_left (abs_add_le (S-T) (T-M)) _)) _)
  have hCapScaled := mul_le_mul_of_nonneg_left hCap hδ.le
  have hb2Scaled := mul_le_mul_of_nonneg_left hb2 hδ.le
  have hδX := mul_pos hδ hX
  have hFinal : |S-(8/3:ℝ)*c|<δ*c := by
    rw [show (S-T)+(T-M)+(M-(8/3:ℝ)*b)+(8/3:ℝ)*(b-c)=S-(8/3:ℝ)*c by ring] at h
    nlinarith only [h,hT,hS,hM,hR,hCapScaled,hb2Scaled,hδX]
  change |S/c-8/3|<δ
  rw [show S/c-8/3=(S-(8/3:ℝ)*c)/c by field_simp,abs_div,abs_of_pos hc0]
  exact (div_lt_iff₀ hc0).mpr hFinal

private theorem native_rank_C4_window_tail_on_carriers
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ≤1)
    (hMean : Tendsto (fun n=>prob (t4RankN n) (fun r=>
      decide (δ/4≤|nativeC4PrefixSuffixMeanRatio n r-8/3|))) atTop (𝓝 0)) :
    Tendsto (fun i=>prob (t4RankN (Fintype.card (W i)+2))
      (fun r=>decide (δ≤nativeRankC4Error (Fintype.card (W i)+2) r))) atTop (𝓝 0) := by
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
    simpa only [zero_div,add_zero,mul_zero,show -(1/100:ℝ)=-1/100 by ring] using! (h1.add h2).const_mul (5:ℝ)
  let d (n : ℕ) (r : ActualRank (physicalCompleteOffers n)) :=
    (δ/100000000:ℝ)/(n:ℝ)≤|observedDensity (nativeC4ObservedRoot n r)-nativeC4PrefixPredictedDensity n r|
  let m (n : ℕ) (r : ActualRank (physicalCompleteOffers n)) :=
    δ/4≤|nativeC4PrefixSuffixMeanRatio n r-8/3|
  let e (i : ℕ) := 2*(N i:ℝ)^(-1:ℝ)+L (N i)+
    prob (t4RankN (N i)) (fun r=>decide (d (N i) r))+
    prob (t4RankN (N i)) (fun r=>decide (m (N i) r))
  have hE0 : Tendsto e atTop (𝓝 0) := by
    have h1 := (((tendsto_rpow_neg_atTop (show (0:ℝ)<1 by norm_num)).comp hCast).comp hN).const_mul 2
    have hD := (native_C4_density_prediction_tail (δ/100000000:ℝ) hE).comp hN
    simpa [e,d,m] using ((h1.add (hL.comp hN)).add hD).add (hMean.comp hN)
  let bad (i : ℕ) := prob (t4RankN (N i)) (fun r=>decide (δ≤nativeRankC4Error (N i) r))
  have hFail : ∀ᶠ i in atTop,bad i≤e i := by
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
    have hIncl (r : ActualRank (physicalCompleteOffers n)) (hBad : δ≤nativeRankC4Error n r) : ∃ j,f j r := by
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
      have h4 : |nativeC4PrefixSuffixMeanRatio n r-8/3|<δ/4 := lt_of_not_ge (fun H=>h ⟨3,H⟩)
      exact (not_lt_of_ge hBad) (native_C4_prefix_window_to_terminal δ hδ hδ1 (W i) r hn h0 h1 h3 h4)
    change prob (t4RankN n) (fun r=>decide (δ≤nativeRankC4Error n r))≤e i
    have h : prob (t4RankN n) (fun r=>decide (δ≤nativeRankC4Error n r)) ≤
        ∑ j, prob (t4RankN n) (fun r=>decide (f j r)) := by
      refine le_trans ?_ (t4_prob_finite_exists (t4RankN n) f)
      apply prob_mono_on
      intro r _ hr
      exact @decide_eq_true _ Fintype.decidableExistsFintype (hIncl r (of_decide_eq_true hr))
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ] at h
    simp [f] at h
    exact h.trans (by dsimp only [e,n,b] at hNoise' ⊢; linarith only [hD,hNoise'])

  change Tendsto bad atTop (𝓝 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE0 ?_ hFail
  exact Eventually.of_forall (fun i => sum_nonneg (fun r hr =>
    mul_nonneg ((t4RankN (N i)).weight_nonneg r hr)
      (by unfold bit; split <;> norm_num)))

set_option maxHeartbeats 1100000 in
/-- A two-sided tail of the signed four-cycle ratio of the actual terminal graph,
centred at the edge density observed in that graph. -/
theorem native_rank_C4_error_tail_of_prefix_mean
    (hMean : ∀ η : ℝ, 0<η → Tendsto (fun n=>prob (t4RankN n) (fun r=>
      decide (η≤|nativeC4PrefixSuffixMeanRatio n r-8/3|))) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0<ε → Tendsto (fun n=>prob (t4RankN n) (fun r=>
      decide (ε≤nativeRankC4Error n r))) atTop (𝓝 0) := by
  intro ε hε
  let δ := min ε 1
  have hδ : 0<δ := lt_min hε (by norm_num)
  have hδ1 : δ≤1 := min_le_right _ _
  have hδε : δ≤ε := min_le_left _ _
  have hCard : Tendsto (fun n : ℕ => Fintype.card (Fin n)) atTop atTop := by
    simpa only [Fintype.card_fin] using! (tendsto_id : Tendsto (id : ℕ → ℕ) atTop atTop)
  have hShift := native_rank_C4_window_tail_on_carriers (W:=Fin) hCard δ hδ hδ1
    (hMean (δ/4) (by positivity))
  let tail (n : ℕ) := prob (t4RankN n) (fun r=>decide (δ≤nativeRankC4Error n r))
  change Tendsto (fun i : ℕ => tail (Fintype.card (Fin i)+2)) atTop (𝓝 0) at hShift
  have hShift' : Tendsto (fun i : ℕ => tail (i+2)) atTop (𝓝 0) :=
    by simpa only [Fintype.card_fin] using hShift
  have hδTail : Tendsto tail atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 2).1 hShift'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδTail
  · exact Eventually.of_forall (fun n => sum_nonneg (fun r hr =>
      mul_nonneg ((t4RankN n).weight_nonneg r hr) (by unfold bit; split <;> norm_num)))
  · apply Eventually.of_forall
    intro n
    apply prob_mono_on
    intro r _ hr
    exact decide_eq_true (hδε.trans (of_decide_eq_true hr))

#print axioms native_C4_prefix_window_to_terminal
#print axioms native_rank_C4_error_tail_of_prefix_mean
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

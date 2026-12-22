module

public import TerminalDegreeLateEnergyThinSameMMean
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.GlobalRankLaw JSP960.BookSingleSurvival.PrefixMixture
open scoped BigOperators Topology Classical
noncomputable section

def nativeC4ObservedRoot (n : ℕ) (r : ActualRank (physicalCompleteOffers n)) :=
  terminalEdgeMask (c4PhaseHost n
    (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r))

def nativeC4EmpiricalSuffixMeanRatio (n : ℕ) (r : ActualRank (physicalCompleteOffers n)) : ℝ :=
  nativeTerminalC4Mean n (physicalCompleteOffers n)
    (host (physicalCompleteGraph n) (nativeC4OriginalPrefix n r))
    (observedDensity (nativeC4ObservedRoot n r)) /
  centeredC4Capacity (nativeC4ObservedRoot n r)

theorem native_C4_carrier_scale_good (W : Type*) [Fintype W] [DecidableEq W]
    (hn : 6≤Fintype.card W+2) (r : ActualRank (physicalCompleteOffers (Fintype.card W+2)))
    (hD : degreeEnergyNativeWindowBad (Fintype.card W+2) r=false) :
    let n := (Fintype.card W+2)
    let A := nativeC4ObservedRoot n r
    0≤observedDensity A ∧ observedDensity A≤2*(n:ℝ)^(-1/2:ℝ) ∧
      (n:ℝ)^(3/2:ℝ)/4096≤centeredC4Capacity A := by
  classical
  intro n A
  have hCount : Fintype.card (W⊕Bool)=n := by simp [n,Fintype.card_sum]
  have h := degree_gate_centeredC4Capacity_bound (physicalStaticRankCarrier W r).1
    (hCount.symm ▸ hn) (degree_energy_carrier_window W r hD)
  have hMask : (physicalStaticRankCarrier W r).1=fun u v=>A (staticCarrierRelabel W u) (staticCarrierRelabel W v) :=
    physical_rank_carrier_c4_mask W r
  rw [hMask] at h
  have hDen := relabel_observedDensity (staticCarrierRelabel W) A
  dsimp only at h
  rw [hDen,hCount] at h
  unfold centeredC4Capacity at h ⊢
  simpa only [hDen,hCount,Fintype.card_fin] using h

theorem actual_static_sameM_TV_one_of_empirical_suffix_mean
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (hMean : Tendsto (fun n=>prob (t4RankN n) (fun r=>
      decide ((1/8:ℝ)≤|nativeC4EmpiricalSuffixMeanRatio n r-8/3|)))
      atTop (𝓝 0)) :
    Tendsto (fun i=>nativeSameMTV (W i)) atTop (𝓝 1) := by
  classical
  let N (i : ℕ) := Fintype.card (W i)+2
  let ε : ℝ := 1/32768
  let L (n : ℕ) := 5*((n:ℝ)^(-1:ℝ)+(n:ℝ)^(-1/100:ℝ)/(ε/2560)^2)
  have hN : Tendsto N atTop atTop := (tendsto_add_atTop_nat 2).comp hInf
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hPower := ((tendsto_rpow_atTop (show (0:ℝ)<1/200 by norm_num)).comp hCast).eventually_ge_atTop (2:ℝ)
  have hWide : ∀ᶠ n : ℕ in atTop,2*(n:ℝ)^(-1/2:ℝ)≤(n:ℝ)^(-99/200:ℝ) := by
    filter_upwards [hPower,eventually_ge_atTop (6:ℕ)] with n hP h6
    have h0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    change 2 ≤ (n:ℝ)^(1/200:ℝ) at hP
    have h := mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg h0.le (-1/2:ℝ))
    rw [←Real.rpow_add h0] at h
    convert h using 2 ; norm_num
  have hL : Tendsto L atTop (𝓝 0) := by
    dsimp [L]
    have h1 := (tendsto_rpow_neg_atTop (show (0:ℝ)<1 by norm_num)).comp hCast
    have h2 := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/100 by norm_num)).comp hCast).div_const ((ε/2560)^2)
    simpa only [zero_div,add_zero,mul_zero,Function.comp_def,show -(1/100:ℝ)=-1/100 by ring]
      using (h1.add h2).const_mul (5:ℝ)
  let err (i : ℕ) := 2*(N i:ℝ)^(-1:ℝ)+L (N i)+prob (t4RankN (N i))
    (fun r=>decide ((1/8:ℝ)≤|nativeC4EmpiricalSuffixMeanRatio (N i) r-8/3|))
  have hErr : Tendsto err atTop (𝓝 0) := by
    have h1 := (((tendsto_rpow_neg_atTop (show (0:ℝ)<1 by norm_num)).comp hCast).comp hN).const_mul 2
    simpa [err] using (h1.add (hL.comp hN)).add (hMean.comp hN)
  let Good (i : ℕ) := prob (t4RankN (N i)) (nativeRankC4Window (N i))
  have hBad : ∀ᶠ i in atTop,prob (t4RankN (N i)) (fun r=> !nativeRankC4Window (N i) r)≤err i := by
    filter_upwards [hN.eventually hWide,hN.eventually (eventually_ge_atTop (6:ℕ)),
      hN.eventually (degree_energy_native_window_tail 1 (by norm_num)),
      hN.eventually (actual_C4_noise_uniform_center ε (by norm_num [ε]))] with i hWide hn hD hNoise
    let n := N i
    let p (r : ActualRank (physicalCompleteOffers n)) := observedDensity (nativeC4ObservedRoot n r)
    let D := t4RankN n
    let B (r : ActualRank (physicalCompleteOffers n)) :=
      0≤p r ∧ p r≤(n:ℝ)^(-99/200:ℝ) ∧
      ε*(n:ℝ)^(3/2:ℝ)≤|nativeC4OriginalLateNoise n (p r) r|
    let M (r : ActualRank (physicalCompleteOffers n)) := (1/8:ℝ)≤|nativeC4EmpiricalSuffixMeanRatio n r-8/3|
    have hNoise' : prob D (fun r=>decide (B r))≤L n := hNoise p
    have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hIncl : prob D (fun r=> !nativeRankC4Window n r) ≤
        prob D (degreeEnergyNativeWindowBad n) + prob D (fun r=>decide (B r)) + prob D (fun r=>decide (M r)) := by
      unfold prob
      simp only [←sum_add_distrib,←mul_add]
      apply sum_le_sum
      intro r hr
      apply mul_le_mul_of_nonneg_left _ (D.weight_nonneg r hr)
      cases hd : degreeEnergyNativeWindowBad n r
      · by_cases hb : B r
        · cases hG : nativeRankC4Window n r <;> by_cases hm : M r <;> simp [bit,hb,hm]
        · by_cases hm : M r
          · cases hG : nativeRankC4Window n r <;> simp [bit,hb,hm]
          · have h := native_C4_carrier_scale_good (W i) hn r hd
            change 0≤p r ∧ p r≤2*(n:ℝ)^(-1/2:ℝ) ∧
              (n:ℝ)^(3/2:ℝ)/4096≤centeredC4Capacity (nativeC4ObservedRoot n r) at h
            let cap := centeredC4Capacity (nativeC4ObservedRoot n r)
            have hCap : 0<cap := (div_pos (Real.rpow_pos_of_pos hn0 _) (by norm_num)).trans_le h.2.2
            have hN : |nativeC4OriginalLateNoise n (p r) r|<ε*(n:ℝ)^(3/2:ℝ) := by
              exact lt_of_not_ge fun hh=>hb ⟨h.1,h.2.1.trans hWide,hh⟩
            have hFrac : |nativeC4OriginalLateNoise n (p r) r|/cap<(1/8:ℝ) := by
              apply (div_lt_iff₀ hCap).mpr
              exact hN.trans_le (by dsimp [ε]; linarith only [h.2.2])
            have hDiff : |nativeTerminalEmpiricalC4Ratio n
                  (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r)-
                  nativeC4EmpiricalSuffixMeanRatio n r| = |nativeC4OriginalLateNoise n (p r) r|/cap := by
              unfold nativeTerminalEmpiricalC4Ratio nativeC4EmpiricalSuffixMeanRatio nativeC4OriginalLateNoise
              change |_/cap-_/cap|=|_|/cap
              rw [←sub_div,abs_div,abs_of_pos hCap]
              rfl
            have ht : |nativeTerminalEmpiricalC4Ratio n
                  (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r)-8/3|<1/4 := by
              have hh := abs_sub_le (nativeTerminalEmpiricalC4Ratio n
                (actualRankTerminal (physicalCompleteOffers n) (physicalCompleteGraph n) r))
                (nativeC4EmpiricalSuffixMeanRatio n r) (8/3)
              rw [hDiff] at hh
              have hm' : |nativeC4EmpiricalSuffixMeanRatio n r-8/3|<1/8 := lt_of_not_ge hm
              linarith only [hh,hFrac,hm']
            have hg : nativeRankC4Window n r=true := decide_eq_true ht
            simp [bit,hg,hb,hm]
      · cases hG : nativeRankC4Window n r <;> by_cases hb : B r <;> by_cases hm : M r <;> norm_num [bit,hd,hG,hb,hm]
    exact hIncl.trans (by dsimp [err,n,M]; linarith only [hD,hNoise'])
  have hG : Tendsto Good atTop (𝓝 1) := by
    have hUp : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hLow := hErr.const_sub (1:ℝ)
    rw [sub_zero] at hLow
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow hUp
    · filter_upwards [hBad] with i h
      have H := actual_gate_probability_complement (t4RankN (N i)) (nativeRankC4Window (N i))
      dsimp [Good]; linarith
    · apply Eventually.of_forall
      intro i
      have H := actual_gate_probability_complement (t4RankN (N i)) (nativeRankC4Window (N i))
      have h0 : 0≤prob (t4RankN (N i)) (fun r=> !nativeRankC4Window (N i) r) := by
        apply sum_nonneg; intro r hr
        exact mul_nonneg ((t4RankN (N i)).weight_nonneg r hr) (by unfold bit; split <;> norm_num)
      dsimp [Good]; linarith
  exact actual_static_sameM_TV_one_of_true_C4 hInf (hG.congr (fun i=>(physical_rank_C4_window (W i)).symm))

#print axioms actual_static_sameM_TV_one_of_empirical_suffix_mean
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

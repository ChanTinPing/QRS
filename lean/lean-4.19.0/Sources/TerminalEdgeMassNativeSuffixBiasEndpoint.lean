module

public import TerminalEdgeMassNativeSuffixMeanBiasActual
public import BookPrivateCavitySameMStaticTrueDegreeGateHostScalarPrefixTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.CriticalQuery JSP960.CriticalQuery.Predictable JSP960.CriticalQuery.FixedSample JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation PrefixCompletion GlobalRankLaw IntegerCut JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators Topology
noncomputable section

def degreeGateNativeSuffixMeanBias (n : ℕ) (base : Offer) (G : Graph) :=
  |nativeTerminalEdgeMassMean n (physicalCompleteOffers n) G-degreeGateEdgeMassScore n base G|

set_option maxHeartbeats 1300000 in
theorem native_actual_suffix_mean_bias_small {a : ℝ} (ha : 0<a) (haγ : a<canonicalBFLGamma)
    (base : Offer) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n : ℕ=>prob (nativeRankSampleLaw n) (fun w=>decide (ε*(n:ℝ)^(9/8:ℝ) <
      degreeGateNativeSuffixMeanBias n base (t4ActualPrefixHost n w)))) atTop (𝓝 0) := by
  let c := a/12
  have hc : 0<c := by dsimp [c]; linarith
  have haη : a≤2*sharedCutEta := haγ.le.trans (by norm_num [canonicalBFLGamma,canonicalBFLM,sharedCutEta])
  have hca : 6*c≤a := by dsimp [c]; linarith
  have hcm : 6*c≤1/2 := by
    have H : 2*sharedCutEta≤1/2 := by norm_num [sharedCutEta]
    exact hca.trans (haη.trans H)
  obtain ⟨r,hStrong⟩ := degree_gate_strong_prefix_base_loss hc hca (hca.trans haη) hcm 1 (by norm_num)
  have hRisk := late_degree_wedge_rate (δ:=1/8) ha (by norm_num [sharedCutEta])
  have hNat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hB1 := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1 by norm_num)).comp hNat).const_mul (2:ℝ)
  have hB8 := ((tendsto_rpow_neg_atTop (show (0:ℝ)<8 by norm_num)).comp hNat).const_mul (5:ℝ)
  have hB := ((hB8.add hB1).add (hRisk.const_mul (2/ε)))
  simp only [mul_zero,add_zero] at hB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB (Eventually.of_forall ?_) ?_
  · intro n
    exact sum_nonneg fun z hz=>mul_nonneg ((nativeRankSampleLaw n).weight_nonneg z hz)
      (by unfold bit; split <;> norm_num)
  filter_upwards [hStrong,eventually_native_suffix_edge_mean_bias ha haη,
    late_degree_actual_annealed_wedge_risk ha 8 (by norm_num),
    t4_eventually_cut_gate ha haγ 8 (by norm_num),eventually_ge_atTop (12:ℕ)] with n hS hMean hRisk hBad hn
  let N := (n:ℝ)
  let T := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let A := degreeGateStrongPrefix n r a
  let good := t4ActualGood n a
  let b := degreeGateNativeSuffixMeanBias n base
  let t := ε*N^(9/8:ℝ)
  have hN : 0<N := by dsimp [N]; exact_mod_cast (show 0<n by omega)
  have ht : 0<t := by dsimp [t]; positivity
  have hrisk0 : 0≤2/√N := by positivity
  have hPay : guardedHostMean T A b H 0 g≤(2/√N)*(N^3*t4CutError a 8 2 3 n) := by
    refine (degree_gate_guarded_mean_mono_terminal T A b
      (fun G=>(2/√N)*lateDegreeAllWedgeRisk 8 n G) H 0 g ?_).trans ?_
    · intro G hG
      exact hMean G (by simpa only [Nat.zero_add] using hG.1) base
    · rw [guardedHostMean_mul]
      apply mul_le_mul_of_nonneg_left _ hrisk0
      refine (degree_gate_guarded_mean_restrict T A good (lateDegreeAllWedgeRisk 8 n)
        (fun G=>sum_nonneg fun v _=>sum_nonneg fun y _=>sum_nonneg fun z _=>
          late_degree_actual_wedge_risk_nonneg 8 n G v y z)
        (fun _ _ h=>h.1) H 0 g).trans ?_
      rw [t4_guarded_mean_eq_prefix_value]
      exact hRisk
  have hTail := degree_gate_strong_edge_mass_prefix_tail n r a b (fun _=>abs_nonneg _) t ht
  have hSplit :
      prob (nativeRankSampleLaw n) (fun w=>decide (t<b (t4ActualPrefixHost n w)))≤
      prob (actualRankLaw T) (fun w=>!actualRankGate T H g good w)+
      prob (actualRankLaw T) (fun w=>decide (traceGood good 0 g (t4ActualPrefixTrace n w) ∧
        t<b (t4ActualPrefixHost n w))) := by
    change prob (actualRankLaw T) _ ≤ _
    unfold prob
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro w hw
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ ((actualRankLaw T).weight_nonneg w hw)
    change bit (decide (t<b (t4ActualPrefixHost n w))) ≤
      bit (!(decide (traceGood good 0 g (t4ActualPrefixTrace n w))))+
      bit (decide (traceGood good 0 g (t4ActualPrefixTrace n w) ∧ t<b (t4ActualPrefixHost n w)))
    by_cases h₁ : traceGood good 0 g (t4ActualPrefixTrace n w) <;>
      by_cases h₂ : t<b (t4ActualPrefixHost n w) <;> simp [h₁,h₂,bit]
  refine hSplit.trans ((add_le_add hBad (hTail.trans (add_le_add hS
    (div_le_div_of_nonneg_right hPay ht.le)))).trans_eq ?_)
  change _=5*N^(-(8:ℝ))+2*N^(-(1:ℝ))+
    2/ε*(N^3*t4CutError a 8 2 3 n/N^(3/2+1/8:ℝ))
  unfold t
  rw [Real.sqrt_eq_rpow,show (3/2+1/8:ℝ)=1/2+9/8 by ring, Real.rpow_add hN]
  field_simp [hε.ne']; ring

#print axioms native_actual_suffix_mean_bias_small

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

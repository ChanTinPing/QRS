module

public import TrueFourCycleEffectiveProxyForecastNativeABI
public import BookPrivateCavitySameMStaticTrueDegreeGateHostEdgeMassFinish
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Set Finset Filter JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive
open JSP960.CriticalQuery.FixedSample
open scoped Classical BigOperators Topology
noncomputable section

def effectiveProxyNominalCenter (n : ℕ) : ℝ := nativeDegreeScale n/(n:ℝ)

theorem effective_proxy_forecast_normalized_center_tail (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n : ℕ => prob (actualRankLaw (physicalCompleteOffers n)) (fun ξ => decide
      (ε < (n:ℝ)^(2/3:ℝ) *
        |nativeC4PrefixPredictedDensity n ξ-effectiveProxyNominalCenter n|)))
      atTop (𝓝 0) := by
  classical
  let A (n : ℕ) := prob (t4RankN n) (fun ξ=>decide
    ((ε/3)/(n:ℝ) ≤
      |observedDensity (nativeC4ObservedRoot n ξ)-nativeC4PrefixPredictedDensity n ξ|))
  let B (n : ℕ) := prob (nativeRankSampleLaw n) (nativeNominalEdgeBiasBad (ε/12) n)
  have hA : Tendsto A atTop (𝓝 0) :=
    native_C4_density_prediction_tail (ε/3) (by positivity)
  have hB : Tendsto B atTop (𝓝 0) :=
    degree_gate_true_terminal_edge_precision (ε/12) (by positivity)
  have hcast := (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hDet := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<5/6)).comp hcast).const_mul (2:ℝ)
  have hLim := hA.add hB
  simp only [add_zero] at hLim
  simp only [mul_zero] at hDet
  apply squeeze_zero' _ _ hLim
  · exact Eventually.of_forall fun n => by
      unfold prob
      exact sum_nonneg fun ξ hξ => mul_nonneg ((actualRankLaw _).weight_nonneg ξ hξ)
        (by unfold bit; split <;> norm_num)
  · filter_upwards [hDet.eventually_le_const (show 0<ε/3 by positivity),
      eventually_ge_atTop (2:ℕ)] with n hDet hn
    let P := actualRankLaw (physicalCompleteOffers n)
    let N := (n:ℝ)
    let d := nativeDegreeScale n
    let F (ξ : ActualRank (physicalCompleteOffers n)) := decide
      ((ε/3)/N ≤ |observedDensity (nativeC4ObservedRoot n ξ)-nativeC4PrefixPredictedDensity n ξ|)
    let L (ξ : ActualRank (physicalCompleteOffers n)) := nativeNominalEdgeBiasBad (ε/12) n ξ
    have hn₂ : 2≤N := by unfold N; exact_mod_cast hn
    have hn₀ : 0<N := by linarith
    have hn₁ : 0<N-1 := by linarith
    have hd : 0≤d := by unfold d nativeDegreeScale; positivity
    have hdU : d≤√N := Real.sqrt_le_sqrt (by change N/2≤N; linarith)
    have hInv : 2/(N*(N-1)) ≤ 4/(N*N) := by
      apply (div_le_div_iff₀ (mul_pos hn₀ hn₁) (mul_pos hn₀ hn₀)).2
      have H := mul_le_mul_of_nonneg_left (show 2*N≤4*(N-1) by linarith) hn₀.le
      nlinarith only [H]
    have hdshift : N^(2/3:ℝ)*|d/(N-1)-d/N| ≤ 2*N^(-(5/6):ℝ) := by
      have hEq : d/(N-1)-d/N=d/(N*(N-1)) := by
        field_simp [hn₀.ne',hn₁.ne']
        ring
      rw [hEq,abs_of_nonneg (div_nonneg hd (by positivity))]
      calc
        _ ≤ N^(2/3:ℝ)*(2*√N/(N*N)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have H := mul_le_mul hInv hdU hd (by positivity)
          linear_combination H / 2
        _ = _ := by
          have hNpow : N*N=N^(2:ℝ) := by rw [Real.rpow_two,pow_two]
          have hr : (N^(2:ℝ))⁻¹=N^(-2:ℝ) := (Real.rpow_neg hn₀.le _).symm
          rw [Real.sqrt_eq_rpow,hNpow,div_eq_mul_inv _ (N^(2:ℝ)),hr]
          calc
            _ = 2*(N^(2/3:ℝ)*N^(1/2:ℝ)*N^(-2:ℝ)) := by ring
            _ = _ := by rw [←Real.rpow_add hn₀,←Real.rpow_add hn₀];norm_num
    change prob P _ ≤ prob P F+prob P L
    refine (prob_mono_on P _ (fun ξ=>F ξ || L ξ) ?_).trans (finite_prob_or_bound _ _ _)
    intro ξ _ hBad
    apply Bool.eq_true_of_not_eq_false
    intro hFalse
    simp only [Bool.or_eq_false_iff] at hFalse
    let M := nativeActualTerminalEdges n ξ
    let p := observedDensity (nativeC4ObservedRoot n ξ)
    let q := nativeC4PrefixPredictedDensity n ξ
    have hLate : |p-q|≤(ε/3)/N := by
      have H : ¬(ε/3)/N≤|p-q| := by simpa only [F,decide_eq_false_iff_not] using hFalse.1
      exact (lt_of_not_ge H).le
    have hEdge : |M-N*d/2|≤(ε/12)*N^(4/3:ℝ) := by
      exact le_of_not_gt (by simpa only [L,nativeNominalEdgeBiasBad,decide_eq_false_iff_not] using hFalse.2)
    have hLateS : N^(2/3:ℝ)*|q-p|≤ε/3 := by
      rw [abs_sub_comm q p]
      have H : N^(2/3:ℝ) ≤ N :=
        (Real.rpow_le_rpow_of_exponent_le (show 1≤N by linarith)
          (show (2/3:ℝ)≤1 by norm_num)).trans_eq (Real.rpow_one N)
      calc
        _ ≤ N*((ε/3)/N) := mul_le_mul H hLate (abs_nonneg _) hn₀.le
        _ = _ := by field_simp [hn₀.ne']; ring
    have hp : p=2*M/(N*(N-1)) := by
      simpa only [p,M,N,native_terminal_edge_score_eq_original_count] using native_C4_density_exact_edge_mass n ξ
    have hEq : |p-d/(N-1)|=(2/(N*(N-1)))*|M-N*d/2| := by
      rw [hp,show 2*M/(N*(N-1))-d/(N-1) = (2/(N*(N-1)))*(M-N*d/2) by
        field_simp [hn₀.ne',hn₁.ne'];ring,abs_mul,abs_of_nonneg (by positivity : 0≤2/(N*(N-1)))]
    have hEdgeS : N^(2/3:ℝ)*|p-d/(N-1)|≤ε/3 := by
      rw [hEq]
      calc
        _ ≤ N^(2/3:ℝ)*((4/(N*N))*((ε/12)*N^(4/3:ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hInv hEdge (abs_nonneg _) (by positivity)) (by positivity)
        _ = _ := by
          have H : N^(2/3:ℝ)*N^(4/3:ℝ)=N*N := by
            rw [←Real.rpow_add hn₀]
            norm_num [Real.rpow_two,pow_two]
          calc
            _ = (ε/3)*(N^(2/3:ℝ)*N^(4/3:ℝ))/(N*N) := by ring
            _ = _ := by rw [H];field_simp [hn₀.ne']; ring
    have hTri : |q-d/N|≤|q-p|+|p-d/(N-1)|+|d/(N-1)-d/N| :=
      (abs_sub_le q (d/(N-1)) (d/N)).trans
        (add_le_add_right (abs_sub_le q p (d/(N-1))) _)
    have H := mul_le_mul_of_nonneg_left hTri (by positivity : 0≤N^(2/3:ℝ))
    simp only [mul_add] at H
    have hAll : N^(2/3:ℝ)*|q-d/N|≤ε := by
      linarith only [H,hLateS,hEdgeS,hdshift.trans hDet]
    exact (not_lt_of_ge hAll) (of_decide_eq_true hBad)

end
end JSP960.TrueFourCycle

module

public import TrueFourCycleDirectNativeCenter
public import CriticalQueryActualLateNativeCriticalNominalFromEdgeScale
public import CriticalQueryTrueResidualActualNativeGram
public import BookJointSurvivalCanonicalFailure
public import BookJointSurvivalNormalizedMax
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Filter JSP960.CriticalQuery.FixedSample JSP960.TerminalDegreeAdaptive
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.JointRankLaw JSP960.BookSingleSurvival.RankPermutation
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly
open scoped Classical Topology
noncomputable section

/-- Literal realized edge density: the random terminal graph is from
the same original rank realizing the accepted prefix. -/
def directRealizedTerminalCenter (n : ℕ) (r : OriginalRank n) : ℝ :=
  2*nativeActualTerminalEdges n r/((n:ℝ)*((n:ℝ)-1))

theorem direct_terminal_center_mem_window (n : ℕ) (hn : 2≤n) (r : OriginalRank n)
    (hBad : terminalHostDegreeBad n r=false) (hκ : terminalHostDegreeRadius n≤1/4) :
    directRealizedTerminalCenter n r∈Set.Icc 0 (nativeDirectDensityEnvelope 4 n) := by
  let N := (n:ℝ)
  let b := nativeDegreeScale n
  let D := FixedRawHostWindow.mean (terminalSampleHost n r)
  have hN : (2:ℝ)≤N := by unfold N; exact_mod_cast hn
  have hN0 : 0<N := by linarith
  have h1 : 0<N-1 := by linarith
  have hGeom := terminal_host_degree_gate_extract (show 0<n by omega) r hBad hκ
  have hD : 0<D := hGeom.2.2.1
  have hDU : D≤(1+terminalHostDegreeRadius n)*b := hGeom.2.1
  have hs := native_terminal_mean_degree_times_n n (show 0<n by omega) r
  have hCenter : directRealizedTerminalCenter n r=D/(N-1) := by
    change 2*nativeActualTerminalEdges n r/(N*(N-1))=_
    rw [←hs]
    change N*D/(N*(N-1))=_
    field_simp [hN0.ne',h1.ne']
    ring
  have hb0 : 0≤b := by unfold b nativeDegreeScale; positivity
  have hbu : b≤Real.sqrt N := by
    unfold b nativeDegreeScale
    exact Real.sqrt_le_sqrt (by linarith)
  have hD2 : D≤2*Real.sqrt N := by
    calc
      _ ≤ (1+terminalHostDegreeRadius n)*b := hDU
      _ ≤ 2*b := mul_le_mul_of_nonneg_right (by linarith) hb0
      _ ≤ _ := by linarith
  rw [hCenter]
  refine ⟨div_nonneg hD.le h1.le,?_⟩
  have hs0 : 0<Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hInv : N^(-(1:ℝ)/2)=(Real.sqrt N)⁻¹ := by
    rw [Real.sqrt_eq_rpow,show -(1:ℝ)/2=-(1/2) by ring,Real.rpow_neg hN0.le]
  change D/(N-1)≤4*N^(-(1:ℝ)/2)
  rw [hInv,←div_eq_mul_inv]
  apply (div_le_div_iff₀ h1 hs0).mpr
  have hh := mul_le_mul_of_nonneg_right hD2 hs0.le
  nlinarith only [hh,Real.sq_sqrt hN0.le,hN]

/-- Actual terminal rank endpoints, including the genuinely random
realized density from the suffix instead of a supplied/test center. -/
theorem original_jsp960_late_independent_debt_rank_o_n32 (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n))
      (fun r : OriginalRank n=>decide
        (ε*(n:ℝ)^(3/2:ℝ)<nativeDirectLiteralProductDebt n (directRealizedTerminalCenter n r)
          (acceptedTrace (lowerCommonSteps n)
            (scan (physicalCompleteGraph n) (rankList r)).2)))) atTop (𝓝 0) := by
  classical
  let F (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) :=
    decide (∃ p∈Set.Icc 0 (nativeDirectDensityEnvelope 4 n),
      ε*(n:ℝ)^(3/2:ℝ)<nativeDirectLiteralProductDebt n p w)
  let A (n : ℕ) := prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n)
    (physicalCompleteGraph n)) (F n)
  let B (n : ℕ) := prob (actualRankLaw (physicalCompleteOffers n)) (terminalHostDegreeBad n)
  have hA : Tendsto A atTop (𝓝 0) := original_jsp960_late_independent_debt_o_n32 4 ε (by norm_num) hε
  have hB : Tendsto B atTop (𝓝 0) := terminal_host_degree_bad_tendsto
  have hU : Tendsto (fun n=>A n+B n) atTop (𝓝 0) := by simpa using hA.add hB
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
  · exact Filter.Eventually.of_forall fun n=>by
      unfold prob
      exact Finset.sum_nonneg (fun r hr=>mul_nonneg ((actualRankLaw _).weight_nonneg r hr)
        (by unfold bit; split <;> norm_num))
  · filter_upwards [terminal_host_degree_radius_small (1/4) (by norm_num),
      eventually_ge_atTop (2:ℕ)] with n hk hn
    let T := physicalCompleteOffers n
    let g := physicalCompleteGraph n
    let H := lowerCommonSteps n
    let P (r : OriginalRank n) := F n (acceptedTrace H (scan g (rankList r)).2)
    let Q := terminalHostDegreeBad n
    refine le_trans (prob_mono_on (actualRankLaw T) _ (fun r=>P r || Q r) ?_) ?_
    · intro r _ h
      cases hb : Q r
      · have hG : terminalHostDegreeBad n r=false := hb
        have hC := direct_terminal_center_mem_window n hn r hG hk
        have hA : P r=true := decide_eq_true ⟨directRealizedTerminalCenter n r,hC,of_decide_eq_true h⟩
        simp [hb,hA]
      · simp [hb]
    · have hTop := finite_prob_or_bound (actualRankLaw T) P Q
      have hEq : prob (actualRankLaw T) P=A n :=
        rank_accepted_prefix_probability T H g (completeInitial_nodup n) (F n)
      rw [hEq] at hTop
      exact hTop

end
end JSP960.TrueFourCycle

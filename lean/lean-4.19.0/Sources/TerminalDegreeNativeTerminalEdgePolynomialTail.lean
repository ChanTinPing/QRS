module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostEdgeMassFinish
@[expose] public section

/-! Keep the power of the verified scalar mass bound, rather than
rounding it up to the deterministic critical-centering exponent. -/
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.CriticalQuery JSP960.CriticalQuery.FixedSample
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open JSP960.CodegreeMomentAssembly
open scoped Classical Topology BigOperators
noncomputable section

def nativeActualEdgePolynomialBad (n : ℕ) (z : OriginalRank n) : Bool :=
  decide (3*(n:ℝ)^(5/4+1/81920:ℝ) <
    |nativeActualTerminalEdges n z-(n:ℝ)*nativeDegreeScale n/2|)

set_option maxHeartbeats 2000000 in
theorem native_actual_terminal_edge_polynomial_tail :
    Tendsto (fun n=>prob (nativeRankSampleLaw n) (nativeActualEdgePolynomialBad n)) atTop (𝓝 0) := by
  let a := canonicalBFLGamma/2
  let v := canonicalBFLGamma/10000000
  let base : Offer := ⟨0,1,2,by decide,by decide⟩
  have ha : 0<a := by norm_num [a,canonicalBFLGamma,canonicalBFLM]
  have haγ : a<canonicalBFLGamma := by norm_num [a,canonicalBFLGamma,canonicalBFLM]
  have hv : 0<v := by norm_num [v,canonicalBFLGamma,canonicalBFLM]
  have hvγ : v≤canonicalBFLGamma/1000000 := by norm_num [v,canonicalBFLGamma,canonicalBFLM]
  have hvε : v≤canonicalBFLGamma/10000 := hvγ.trans (by norm_num [canonicalBFLGamma,canonicalBFLM])
  have hPrefix := degree_gate_actual_edge_mass_prefix_small ha haγ hv hvγ base
  have hInit := native_degree_initial_mass_error_le ha haγ hv hvε
  have hSuffix := degree_gate_native_edge_mass_terminal_tail_bound ha haγ base
  have hRisk := late_degree_wedge_rate (δ:=1/40960) ha (by norm_num [sharedCutEta])
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hDiag := ((tendsto_rpow_neg_atTop
    (show (0:ℝ)<1/40960-sharedCutEta by norm_num [sharedCutEta])).comp hCast).const_mul (6/4:ℝ)
  have hBad := ((tendsto_rpow_neg_atTop (show (0:ℝ)<8 by norm_num)).comp hCast).const_mul (5:ℝ)
  have hSum := ((hBad.add hPrefix).add (hDiag.add (hRisk.const_mul (3/4:ℝ))))
  simp only [mul_zero,add_zero] at hSum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hSum (Eventually.of_forall ?_) ?_
  · intro n
    exact sum_nonneg fun z hz=>mul_nonneg ((nativeRankSampleLaw n).weight_nonneg z hz)
      (by unfold bit; split <;> norm_num)
  filter_upwards [hInit,hSuffix,eventually_ge_atTop (12:ℕ)] with n hInit hSuffix hn
  let N := (n:ℝ)
  let A := degreeGatePrefixEdgeMassThreshold n
  let B := N^(5/4+1/81920:ℝ)
  let I := degreeGateEdgeMassScore n base (physicalCompleteGraph n)
  have hn1 : 1≤N := by dsimp [N]; exact_mod_cast (show 1≤n by omega)
  have hn0 : 0<N := zero_lt_one.trans_le hn1
  have hA0 : 0<A := Real.rpow_pos_of_pos hn0 _
  have hB0 : 0<B := Real.rpow_pos_of_pos hn0 _
  have hIS : |I-N*nativeDegreeScale n/2|≤B :=
    (hInit base).trans (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have hSquare : (2*B)^2=4*A := by
    unfold B A degreeGatePrefixEdgeMassThreshold
    rw [mul_pow,←Real.rpow_mul_natCast hn0.le]
    norm_num [N]
  have hCmp : prob (nativeRankSampleLaw n) (nativeActualEdgePolynomialBad n) ≤
      prob (nativeRankSampleLaw n) (fun w=>decide (4*A<(nativeActualTerminalEdges n w-I)^2)) := by
    unfold prob
    apply sum_le_sum
    intro w hw
    apply mul_le_mul_of_nonneg_left _ ((nativeRankSampleLaw n).weight_nonneg w hw)
    unfold nativeActualEdgePolynomialBad
    by_cases hW : 3*B< |nativeActualTerminalEdges n w-N*nativeDegreeScale n/2|
    · have H := abs_add_le (nativeActualTerminalEdges n w-I) (I-N*nativeDegreeScale n/2)
      rw [show nativeActualTerminalEdges n w-I+(I-N*nativeDegreeScale n/2)=
        nativeActualTerminalEdges n w-N*nativeDegreeScale n/2 by ring] at H
      have ht : 2*B< |nativeActualTerminalEdges n w-I| := by linarith only [hW,H,hIS]
      have ht' := pow_lt_pow_left₀ ht (by positivity) (by decide : 2≠0)
      rw [hSquare,sq_abs] at ht'
      simpa only [B,N,hW,ht',decide_true,bit] using (le_refl (1:ℝ))
    · change bit (decide (3*B< |nativeActualTerminalEdges n w-N*nativeDegreeScale n/2|))≤_
      rw [decide_eq_false hW]
      simp only [bit,Bool.false_eq_true,if_false]
      split <;> norm_num
  refine hCmp.trans ((hSuffix (4*A) (by positivity)).trans_eq ?_)
  have h4 : 4*A/4=A := by ring
  rw [h4]
  change 5*N^(-(8:ℝ))+degreeGatePrefixEdgeMassBad a base n A+
      N/(4*A)*(6*N^(3/2+sharedCutEta)+3*(N^3*t4CutError a 8 2 3 n)) =
      5*N^(-(8:ℝ))+degreeGatePrefixEdgeMassBad a base n A+
      ((6/4)*N^(-(1/40960-sharedCutEta))+
        (3/4)*(N^3*t4CutError a 8 2 3 n/N^(3/2+1/40960:ℝ)))
  have hRatio : N/(4*A)=(1/4)/N^(3/2+1/40960:ℝ) := by
    change N/(4*N^(5/2+1/40960:ℝ))=_
    rw [show (5/2+1/40960:ℝ)=1+(3/2+1/40960) by ring,Real.rpow_add hn0,Real.rpow_one]
    field_simp [hn0.ne']; ring
  have hTerm : N^(3/2+sharedCutEta)/N^(3/2+1/40960:ℝ)=N^(-(1/40960-sharedCutEta)) := by
    rw [←Real.rpow_sub hn0]
    congr 1
    ring
  rw [hRatio,mul_add]
  rw [show (1/4)/N^(3/2+1/40960:ℝ)*(6*N^(3/2+sharedCutEta))=
      (6/4)*(N^(3/2+sharedCutEta)/N^(3/2+1/40960:ℝ)) by ring,hTerm]
  ring

#print axioms native_actual_terminal_edge_polynomial_tail
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy


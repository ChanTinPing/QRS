module

public import CriticalQueryTrueResidualSimplePathsNativeHost
public import CriticalQueryTrueResidualActualSignedGram
public import CriticalQueryTrueResidualActualResidualLocalCenterRMS
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Filter Finset CriticalQuery.Predictable
open TerminalDegreeAdaptive TerminalDegreeAdaptive.ManySpines RemovalProcess TerminalInvariants
open BookJointSurvival BookJointSurvival.Timeline RemovalTerminalLaw
open BookPrivateCavity BookPrivateCavity.SameM
open BookSingleSurvival GlobalRankLaw HistoryExpectation CodegreeMomentAssembly
open scoped Classical Topology
noncomputable section

def terminalHostSignedGramBad (n : ℕ) (ε : ℝ) (r : OriginalRank n) : Bool :=
  t4ClassicalBit (∃ x y : Fin n, x≠y ∧ ε*(n:ℝ) <
    |residualColumnGram (residualMeanCenteredCodegree (terminalSampleHost n r)) x y|)

theorem terminal_host_degree_bad_tendsto :
    Tendsto (fun n=>prob (actualRankLaw (physicalCompleteOffers n)) (terminalHostDegreeBad n))
      atTop (𝓝 0) := by
  have hInv : Tendsto (fun n : ℕ=> (n:ℝ)^(-(1:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1)).comp tendsto_natCast_atTop_atTop
  have h := hInv.const_mul 2
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun n=>by
      unfold prob
      exact sum_nonneg fun w hw=>mul_nonneg ((actualRankLaw _).weight_nonneg w hw) (by
        unfold bit
        split <;> norm_num)
  · exact terminal_host_degree_bad_small 1 (by norm_num)

theorem terminal_host_degree_relative_extract (n : ℕ) (r : OriginalRank n)
    (h : terminalHostDegreeBad n r=false) (κ : ℝ) (hκ : terminalHostDegreeRadius n≤κ) (x : Fin n) :
    (1-κ)*nativeDegreeScale n≤degreeReal (terminalSampleHost n r) x ∧
    degreeReal (terminalSampleHost n r) x≤(1+κ)*nativeDegreeScale n := by
  have hb : |degreeReal (terminalSampleHost n r) x-nativeDegreeScale n|≤
      terminalHostDegreeRadius n*nativeDegreeScale n := by
    apply le_of_not_gt
    intro he
    have ht : terminalHostDegreeBad n r=true := (t4ClassicalBit_iff _).mpr ⟨x,he⟩
    simp [h] at ht
  have hS : 0≤nativeDegreeScale n := Real.sqrt_nonneg _
  have hu := abs_le.mp (hb.trans (mul_le_mul_of_nonneg_right hκ hS))
  constructor <;> linarith only [hu.1,hu.2]

theorem terminal_host_gram_scalar_small {ε κ : ℝ} (hε : 0<ε) (hκs : κ≤ε/10) :
    ∀ᶠ n : ℕ in atTop,
      2*nativeDegreeScale n*(5*κ*(nativeDegreeScale n)^3/(n:ℝ))+
        4*nativeDegreeScale n*((n:ℝ)^(1/8:ℝ))+8*(nativeDegreeScale n)^3/(n:ℝ) ≤ ε*(n:ℝ) := by
  have hX := eventual_const_rpow_absorption (c:=8/ε) (show (1/2:ℝ)+(1/8:ℝ)<1 by norm_num)
  have hY := eventual_const_rpow_absorption (c:=16/ε) (show (1/2:ℝ)<1 by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℕ),hX,hY] with n hn hX hY
  let d := nativeDegreeScale n
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hd0 : 0≤d := Real.sqrt_nonneg _
  have hd2 : d^2=(n:ℝ)/2 := Real.sq_sqrt (by positivity)
  have hD : d≤(n:ℝ)^(1/2:ℝ) := by
    rw [←Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (by linarith [hn0.le])
  have h1 : 2*d*(5*κ*d^3/(n:ℝ))≤ε*(n:ℝ)/4 := by
    have he : 2*d*(5*κ*d^3/(n:ℝ))=(5*κ/2)*(n:ℝ) := by
      calc
        _ = 10*κ*(d^2)^2/(n:ℝ) := by ring
        _ = _ := by rw [hd2]; field_simp; ring
    rw [he]
    have hh := mul_le_mul_of_nonneg_right hκs hn0.le
    linarith
  have h2 : 4*d*((n:ℝ)^(1/8:ℝ))≤ε*(n:ℝ)/2 := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by norm_num : (0:ℝ)≤4))
      (Real.rpow_nonneg hn0.le (1/8:ℝ))
    have h' : 4*d*((n:ℝ)^(1/8:ℝ))≤4*(n:ℝ)^((1/2:ℝ)+(1/8:ℝ)) := by
      calc
        _≤_ := h
        _=_ := by rw [mul_assoc,←Real.rpow_add hn0]
    rw [div_mul_eq_mul_div,Real.rpow_one] at hX
    have hx := (div_le_iff₀ hε).mp hX
    linarith only [h',hx]
  have h3 : 8*d^3/(n:ℝ)≤ε*(n:ℝ)/4 := by
    have he : 8*d^3/(n:ℝ)=4*d := by
      rw [show d^3=d*d^2 by ring,hd2]
      field_simp
      ring
    rw [he]
    rw [div_mul_eq_mul_div,Real.rpow_one] at hY
    have h := (div_le_iff₀ hε).mp hY
    linarith only [h,hD]
  change 2*d*(5*κ*d^3/(n:ℝ))+4*d*((n:ℝ)^(1/8:ℝ))+8*d^3/(n:ℝ)≤_
  linarith only [h1,h2,h3]

set_option maxHeartbeats 1200000 in
theorem terminal_host_signed_gram_bad_tendsto {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun n=>prob (actualRankLaw (physicalCompleteOffers n)) (terminalHostSignedGramBad n ε))
      atTop (𝓝 0) := by
  let κ := min (ε/10) (1/4)
  have hκ : 0<κ := lt_min (by positivity) (by norm_num)
  have hκ4 : κ≤1/4 := min_le_right _ _
  have hκs : κ≤ε/10 := min_le_left _ _
  have h1 := terminal_host_p3_bad_tendsto hκ
  have h2 := terminal_host_degree_bad_tendsto
  have h3 := terminal_sampleHost_codegree_polynomial_cap (ε:=1/8) (by norm_num)
  have hUpper := (h1.add h2).add h3
  simp only [add_zero] at hUpper
  have hR := eventual_const_rpow_absorption (c:=8/κ) (show -terminalUniformDegreeExponent<0 by
      linarith [terminalUniformDegreeExponent_pos])
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
  · exact Eventually.of_forall fun n=>by
      unfold prob
      exact sum_nonneg fun w hw=>mul_nonneg ((actualRankLaw _).weight_nonneg w hw) (by
        unfold bit
        split <;> norm_num)
  · filter_upwards [eventually_ge_atTop (1:ℕ),hR,terminal_host_gram_scalar_small hε hκs]
      with n hn hR hN
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    rw [div_mul_eq_mul_div,Real.rpow_zero] at hR
    have hRadius : terminalHostDegreeRadius n≤κ := by
      exact ((div_le_iff₀ hκ).mp hR).trans_eq (one_mul _)
    let P := actualRankLaw (physicalCompleteOffers n)
    let B := (n:ℝ)^(1/8:ℝ)
    let code (r : OriginalRank n) := decide (∃ x y, B<codegreeOff (terminalSampleHost n r) x y)
    refine (prob_mono_on P _ (fun r=>(terminalHostP3Bad n κ r || terminalHostDegreeBad n r) || code r)
      (fun r _ hr=>?_)).trans ?_
    · by_contra hBad
      simp only [Bool.or_eq_true,not_or,Bool.not_eq_true] at hBad
      obtain ⟨x,y,hxy,he⟩ := (t4ClassicalBit_iff _).mp hr
      let G := terminalSampleHost n r
      let d := nativeDegreeScale n
      have hD0 : 0≤d := Real.sqrt_nonneg _
      have hTF : NoTriangle G := physical_terminal_sampleHost_isTriangleFree n r
      have hB (x y : Fin n) (hxy : x≠y) : residualRawTwoWalks G x y≤B := by
        apply le_of_not_gt
        intro hgt
        have hc : code r=true := decide_eq_true ⟨x,y,by
          simpa [codegreeOff,hxy,residualRawTwoWalks] using hgt⟩
        simp [hBad.2] at hc
      have hPath (x z : Fin n) (hxz : x≠z) :
          (1-κ)*d^3/(Fintype.card (Fin n):ℝ)≤residualSimpleThreePaths G x z ∧
          residualSimpleThreePaths G x z≤(1+κ)*d^3/(Fintype.card (Fin n):ℝ) := by
        have hh := terminal_host_p3_extract n κ r hBad.1.1 x z hxz
        rw [Fintype.card_fin, mul_div_assoc, mul_div_assoc]
        exact ⟨hh.1.le,hh.2.le⟩
      have hGr := residual_centered_gram_from_uniform_paths G hTF d κ B hD0 hκ.le hκ4
        (Real.rpow_nonneg hn0.le _) (terminal_host_degree_relative_extract n r hBad.1.2 κ hRadius)
        hB hPath x y hxy
      rw [Fintype.card_fin] at hGr
      exact (not_lt_of_ge (hGr.trans hN)) he
    · exact (finite_prob_or_bound P _ _).trans (add_le_add_right (finite_prob_or_bound P _ _) _)

#print axioms terminal_host_signed_gram_bad_tendsto
end
end JSP960.CriticalQuery.FixedSample


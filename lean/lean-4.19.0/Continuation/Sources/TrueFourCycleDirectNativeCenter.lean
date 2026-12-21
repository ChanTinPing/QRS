module

public import TrueFourCycleDirectLiteralTheorem
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.CodegreeMomentAssembly Filter JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def nativeDirectDensityEnvelope (c : ℝ) (n : ℕ) : ℝ :=
  c*(n:ℝ)^(-(1:ℝ)/2)

def nativeDirectClipEnvelope (c : ℝ) (n : ℕ) : ℝ :=
  (4+2*c)*max 0 (benchmark (lowerCommonD n) 1)

/-- Actual chosen admissible-center chart: constants are fixed, and
neither p nor b is an extra probability assumption. -/
theorem eventually_direct_center_chart (c : ℝ) (hc : 0≤c) :
    ∀ᶠ n : ℕ in atTop,
      let P := nativeDirectDensityEnvelope c n
      let b := nativeDirectClipEnvelope c n
      0≤P ∧ P≤1 ∧ P≤c*(n:ℝ)^(-(1:ℝ)/2) ∧ 0≤b ∧ b≤1 ∧
        b≤(4+2*c)*benchmark (lowerCommonD n) 1 ∧ max P (directClipU n)≤b := by
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hSlow := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/10000000000 by norm_num)).comp hCast).const_mul (4+2*c)
  have hFast := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1/2 by norm_num)).comp hCast).const_mul c
  rw [mul_zero] at hSlow hFast
  filter_upwards [hSlow.eventually_le_const (show (0:ℝ)<1 by norm_num),
    hFast.eventually_le_const (show (0:ℝ)<1 by norm_num),
    native_terminal_integer_bounds,eventually_ge_atTop (12:ℕ)] with n hSlow hFast hNum hn
  intro P b
  obtain ⟨hNumD,_,_,_,_,_,_,_,_,hNumSize⟩ := hNum
  let N := (n:ℝ)
  let D := lowerCommonD n
  let β := benchmark D 1
  have hN : 1≤N := by unfold N; exact_mod_cast (show 1≤n by omega)
  have hN0 : 0<N := by linarith
  have hD : 0<D := lt_of_lt_of_le zero_lt_one hNumD
  have hBack := (integer_cut_polynomial_corridor sharedCutEta_lower_admissible.1.le
    (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hn).2.2.1
  have hLower : N^(2/10000000000:ℝ)≤D := by
    change N^(2*sharedCutEta)≤D at hBack
    rwa [show 2*sharedCutEta=(2/10000000000:ℝ) by norm_num [sharedCutEta]] at hBack
  have hUpper : D≤N := by
    have hX : N^(1/8000:ℝ)≤N^(1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
    rw [Real.rpow_one] at hX
    exact (by linarith : D≤1+2*D).trans (hNumSize.trans hX)
  have hβ : 0≤β := (benchmark_pos hD.le (by norm_num : (0:ℝ)≤1)).le
  have hβ2 : β^2=(1+2*D)⁻¹ := by
    dsimp [β]
    rw [benchmark_sq hD.le (by norm_num : (0:ℝ)≤1)]
    simp [JSP960.BookSingleSurvival.OffPathEnvelope.weight]
  have hInv_anti {u v : ℝ} (hu : 0<u) (huv : u≤v) : v⁻¹≤u⁻¹ :=
    inv_anti₀ hu huv
  have hSlowβ : β≤N^(-(1:ℝ)/10000000000) := by
    apply (sq_le_sq₀ hβ (Real.rpow_nonneg hN0.le _)).mp
    rw [hβ2,←Real.rpow_mul_natCast hN0.le,
      show (-(1:ℝ)/10000000000)*(2:ℕ)=-(2/10000000000:ℝ) by norm_num,
      Real.rpow_neg hN0.le]
    exact hInv_anti (Real.rpow_pos_of_pos hN0 _) (by linarith)
  have hFastβ : N^(-(1:ℝ)/2)≤2*β := by
    apply (sq_le_sq₀ (Real.rpow_nonneg hN0.le _) (by positivity)).mp
    rw [←Real.rpow_mul_natCast hN0.le,show (-(1:ℝ)/2)*(2:ℕ)=(-1:ℝ) by norm_num,
      Real.rpow_neg_one,mul_pow,hβ2]
    rw [←div_eq_mul_inv,←one_div]
    exact (div_le_div_iff₀ hN0 (by positivity)).mpr (by linarith)
  have hP0 : 0≤P := by unfold P nativeDirectDensityEnvelope; positivity
  have hPeak : P≤(4+2*c)*β := by
    unfold P nativeDirectDensityEnvelope
    refine (mul_le_mul_of_nonneg_left hFastβ hc).trans ?_
    nlinarith only [hβ]
  have hU : directClipU n≤(4+2*c)*β := by
    have hEta : N^(-nativeC4CutA/4)≤1 := by
      rw [←Real.rpow_zero N]
      exact Real.rpow_le_rpow_of_exponent_le hN (by linarith [native_c4_cut_a_pos])
    unfold directClipU
    exact mul_le_mul_of_nonneg_right (by linarith) hβ
  have hB : b=(4+2*c)*β := by unfold b nativeDirectClipEnvelope; rw [max_eq_right hβ]
  have hFast' : P≤1 := by simpa [P,nativeDirectDensityEnvelope,neg_div] using hFast
  refine ⟨hP0,hFast',le_rfl,?_,?_,?_,?_⟩
  · rw [hB]; positivity
  · rw [hB]; exact (mul_le_mul_of_nonneg_left hSlowβ (by positivity)).trans (by simpa [N,neg_div] using hSlow)
  · exact hB.le
  · rw [hB]; exact max_le hPeak hU

/-- End point of the original cutoff-law independent product sector.
It excludes a bad prefix with probability tending to zero. On all
other prefixes the conclusion is uniform over every realized center
between zero and c/sqrt(n), including a center from the real suffix. -/
theorem original_jsp960_late_independent_debt_o_n32
    (c ε : ℝ) (hc : 0≤c) (hε : 0<ε) :
    Tendsto (fun n : ℕ=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun h=>decide (∃ p∈Set.Icc 0 (nativeDirectDensityEnvelope c n),
        ε*(n:ℝ)^(3/2:ℝ)<nativeDirectLiteralProductDebt n p h))) atTop (𝓝 0) := by
  classical
  apply native_960_late_independent_literal_product_small (nativeDirectDensityEnvelope c)
    (nativeDirectClipEnvelope c) c (4+2*c) ε hc (by positivity) hε
  · intro n
    unfold nativeDirectDensityEnvelope nativeDirectClipEnvelope
    constructor
    · positivity
    · exact mul_nonneg (by positivity) (le_max_left _ _)
  · exact eventually_direct_center_chart c hc

end
end JSP960.TrueFourCycle

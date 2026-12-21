module

public import TrueFourCycleLongInjectiveActualLinkWindow
public import TrueFourCycleEffectivePhysicalAnchorNativePower
public import BookPrivateCavityIntegerCut
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

def longInjectiveWheelDecay (a : ℝ) : ℝ := a/(8*((2^(37:ℕ):ℕ):ℝ))

/-- A fixed (possibly large) integer q resolves the old wheel spectrum
well below the sharper row error divided by n. Improving the wheel
rate itself is not required. -/
theorem eventually_longInjective_actual_spectral_width {a : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) :
    ∃ q : ℕ,∀ᶠ N : ℕ in atTop,
      ∀ i≤lowerCommonSteps N,∀ G,t4ActualGood N a i G →
      let ρ := 2*(N:ℝ)^(-longInjectiveWheelDecay a)
      0≤ρ ∧ ρ^(q+1)≤longInjectiveDelta N i/(N:ℝ) ∧
      ∀ u : GraphVertex G,let T := liveProposals (physicalCompleteOffers N) G
        ‖localLinkDiscrepancy (physicalTransition G T (fun _ hq=>(mem_filter.mp hq).2)
          (sharedBFLD N i)) (graphLeft G) (graphRight G) u‖≤ρ := by
  let b := longInjectiveWheelDecay a
  have hb : 0<b := by unfold b longInjectiveWheelDecay; positivity
  have hba : b≤a := by
    unfold b longInjectiveWheelDecay
    apply div_le_self ha.le
    norm_num
  obtain ⟨q,hq⟩ := exists_nat_gt (4/b)
  refine ⟨q,?_⟩
  have hQ := (div_lt_iff₀ hb).mp hq
  have hQ' : 4≤b*((q+1:ℕ):ℝ) := by push_cast; nlinarith
  let P := bflSignedWeight canonicalBFLM 1 0
  have hP : 0<P := longInjective_weight_pos
  have hPower := tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_atTop longInjective_exponents.1).eventually_ge_atTop (1/P))
  filter_upwards [effective_native_anchor_power_of_strong_prefix ha haε,hPower,
    eventually_ge_atTop (2^(q+1):ℕ),eventually_ge_atTop (12:ℕ)] with N hW hPow hN h12
  intro i hi G hg ρ
  let x := (N:ℝ)
  have hx : 0<x := by unfold x; exact_mod_cast (show 0<N by omega)
  have hx₁ : 1≤x := by unfold x; exact_mod_cast (show 1≤N by omega)
  have hi' : i≤sharedBFLH N := hi
  have hPpow : 1≤longInjectivePower N := by
    have H := mul_le_mul_of_nonneg_left hPow hP.le
    rw [mul_one_div_cancel hP.ne'] at H
    exact H
  have hDen : Real.sqrt (N:ℝ)*sharedBFLp N i≤x := by
    have hC := wheel_integerCut_corridor h12 (show 0≤sharedCutEta by norm_num [sharedCutEta])
      (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) i hi
    have hEq : sharedBFLD N i=wheelCutDensity N (N.choose 2:ℝ) i := rfl
    have hS := Real.sqrt_le_sqrt (show sharedBFLD N i≤x from hEq.symm ▸ hC.2.2.2)
    change Real.sqrt (x*(sharedBFLp N i)^2)≤Real.sqrt x at hS
    rw [Real.sqrt_mul hx.le,Real.sqrt_sq_eq_abs,abs_of_pos (longInjective_density_pos h12 hi')] at hS
    exact hS.trans (Real.sqrt_le_iff.mpr ⟨hx.le, by nlinarith only [hx₁]⟩)
  have hδ : 1/x≤longInjectiveDelta N i := by
    rw [longInjective_delta_exact h12 hi']
    have hp := longInjective_density_pos h12 hi'
    have hDenPos := mul_pos (Real.sqrt_pos.2 hx) hp
    exact (div_le_div_of_nonneg_left (by norm_num) hDenPos hDen).trans
      (div_le_div_of_nonneg_right hPpow hDenPos.le)
  have hρ : 0≤ρ := by unfold ρ; positivity
  refine ⟨hρ,?_,?_⟩
  · have h2N : ((2^(q+1):ℕ):ℝ)≤x := by unfold x; exact_mod_cast hN
    have H : (x^(-b))^(q+1)≤x^(-4:ℝ) := by
      rw [←Real.rpow_mul_natCast hx.le]
      apply Real.rpow_le_rpow_of_exponent_le hx₁
      linarith only [hQ']
    have H' : ρ^(q+1)≤x^(-3:ℝ) := by
      unfold ρ
      rw [mul_pow]
      have hb' : (N:ℝ)^(-longInjectiveWheelDecay a)=x^(-b) := rfl
      rw [hb']
      have hh : (2:ℝ)^(q+1)≤x := by unfold x; exact_mod_cast hN
      refine (mul_le_mul hh H (by positivity) hx.le).trans_eq ?_
      calc
        x*x^(-4:ℝ)=x^(1:ℝ)*x^(-4:ℝ) := by rw [Real.rpow_one]
        _=x^(-3:ℝ) := by rw [←Real.rpow_add hx]; norm_num
    refine H'.trans ?_
    have hd := div_le_div_of_nonneg_right hδ hx.le
    refine (Real.rpow_le_rpow_of_exponent_le hx₁ (show (-3:ℝ)≤-2 by norm_num)).trans ?_
    have hE : x^(-2:ℝ)=(1/x)/x := by
      rw [Real.rpow_neg hx.le,Real.rpow_two]
      field_simp [hx.ne']
      ring
    rw [hE]
    exact hd
  · intro u T
    have H := hW i hi G hg u
    change _≤x^(-a)+x^(-b) at H
    have hR : x^(-a)≤x^(-b) := Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)
    exact H.trans (by unfold ρ; change x^(-a)+x^(-b)≤2*x^(-b); linarith)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

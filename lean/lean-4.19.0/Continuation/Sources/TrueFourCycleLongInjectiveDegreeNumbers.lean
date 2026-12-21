module

public import TrueFourCycleLongInjectiveSharpStripe
public import BookPrivateCavityBFLForwardDegreeAsymptotic
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Real Asymptotics JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

def longInjectiveDegreeThreshold (n i : ℕ) : ℝ :=
  128*(n:ℝ)*longInjectiveDelta n i*Real.log (n:ℝ)

theorem longInjective_weight_pos : 0<bflSignedWeight canonicalBFLM 1 0 := by
  unfold bflSignedWeight
  positivity

theorem longInjective_weight_one : 1≤bflSignedWeight canonicalBFLM 1 0 := by
  unfold bflSignedWeight
  exact one_le_pow₀ (by norm_num)

theorem longInjective_p_le_one {n i : ℕ} (hn : 12≤n) : sharedBFLp n i≤1 := by
  have hm : (0:ℝ)<(n.choose 2:ℝ) := by
    exact_mod_cast Nat.choose_pos (show 2≤n by omega)
  unfold sharedBFLp bflNoiseDensity
  apply (div_le_iff₀ hm).2
  linarith [Nat.cast_nonneg (α:=ℝ) i]

theorem longInjectiveDelta_monotone {n : ℕ} (hn : 12≤n) :
    MonotoneOn (longInjectiveDelta n) (Set.Iic (sharedBFLH n)) := by
  intro i hi j hj hij
  rw [longInjective_delta_exact hn hi,longInjective_delta_exact hn hj]
  have hx : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hpi : 0<sharedBFLp n j := longInjective_density_pos hn hj
  have hm : (0:ℝ)<(n.choose 2:ℝ) := by
    exact_mod_cast Nat.choose_pos (show 2≤n by omega)
  have hP : sharedBFLp n j≤sharedBFLp n i := by
    unfold sharedBFLp bflNoiseDensity
    apply div_le_div_of_nonneg_right _ hm.le
    have hji : (i:ℝ)≤(j:ℝ) := by exact_mod_cast hij
    linarith
  exact div_le_div_of_nonneg_left
    (mul_nonneg longInjective_weight_pos.le (Real.rpow_nonneg hx.le _))
    (mul_pos (Real.sqrt_pos.mpr hx) hpi)
    (mul_le_mul_of_nonneg_left hP (Real.sqrt_nonneg _))

-- Keep the moving exponent: replacing it by the end-of-window δ loses
-- the superpolynomial estimate for early, dense deterministic horizons.
theorem longInjective_degree_exp_lower {n i : ℕ} (hn : 12≤n) (hi : i≤sharedBFLH n)
    (hlog : 1≤Real.log (n:ℝ)) :
    (n:ℝ)^(2*longInjectiveSlack)/288 ≤
      sharedBFLp n i*(longInjectiveDegreeThreshold n i)^2/(144*(2*(n:ℝ))) := by
  let x := (n:ℝ)
  let p := sharedBFLp n i
  let W := bflSignedWeight canonicalBFLM 1 0
  have hx : 0<x := by unfold x; exact_mod_cast (show 0<n by omega)
  have hp : 0<p := longInjective_density_pos hn hi
  have hp1 : p≤1 := longInjective_p_le_one hn
  have hS : 0<Real.sqrt x := Real.sqrt_pos.mpr hx
  have hE :
      p*(longInjectiveDegreeThreshold n i)^2/(144*(2*x)) =
        (128^2:ℝ)*(W^2*x^(2*longInjectiveSlack)*(Real.log x)^2)/(288*p) := by
    unfold longInjectiveDegreeThreshold
    rw [longInjective_delta_exact hn hi]
    change p*(128*x*(W*x^longInjectiveSlack/(Real.sqrt x*p))*Real.log x)^2/(144*(2*x))=_
    have hpow : (x^longInjectiveSlack)^2=x^(2*longInjectiveSlack) := by
      rw [pow_two,←Real.rpow_add hx]
      congr 1
      ring
    rw [←hpow]
    simp only [mul_pow,div_pow,Real.sq_sqrt hx.le]
    field_simp [hx.ne',hp.ne']
    ring
  rw [hE]
  apply (le_div_iff₀ (show 0<288*p by positivity)).2
  have hW : (1:ℝ)≤W := longInjective_weight_one
  have hL : 1≤Real.log x := hlog
  have hW2 : (1:ℝ)≤W^2 := one_le_pow₀ hW
  have hL2 : (1:ℝ)≤(Real.log x)^2 := one_le_pow₀ hL
  have hWL : (1:ℝ)≤W^2*(Real.log x)^2 := one_le_mul_of_one_le_of_one_le hW2 hL2
  have hxp : 0≤x^(2*longInjectiveSlack) := Real.rpow_nonneg hx.le _
  have hU := mul_le_mul_of_nonneg_left hp1 hxp
  have hLo := mul_le_mul_of_nonneg_left hWL hxp
  nlinarith only [hU,hLo,hxp]

theorem eventually_longInjective_degree_numbers (k : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ i≤sharedBFLH n,
      longInjectiveDelta n i∈Set.Icc 0 (1/2:ℝ) ∧
      0≤longInjectiveDegreeThreshold n i ∧
      longInjectiveDegreeThreshold n i≤(n:ℝ) ∧
      2*(n:ℝ)*Real.exp (-sharedBFLp n i*(longInjectiveDegreeThreshold n i)^2/
        (144*(2*(n:ℝ)))) ≤ 2*(n:ℝ)^(-k) := by
  let W := bflSignedWeight canonicalBFLM 1 0
  have hg := longInjective_exponents.2.2.1
  have hs := longInjective_exponents.1
  have hsmall := (isLittleO_log_rpow_atTop hg).bound
    (show 0<1/(128*W) by exact one_div_pos.mpr (mul_pos (by norm_num) longInjective_weight_pos))
  have hLogNat : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hExp := eventually_degree_error_is_superpoly (eta:=1/4-longInjectiveSlack)
    (K:=k) (by linarith only [hs])
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hsmall, hLogNat.eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually hExp,eventually_ge_atTop (12:ℕ)] with n hSm hLog hExp hn
  intro i hi
  have hx : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  obtain ⟨hζ,hζU⟩ := sharedBFL_zeta_bound (M:=canonicalBFLM) (γ:=longInjectiveGamma)
    hn hi (by norm_num [canonicalBFLM])
  have hd : 0≤longInjectiveDelta n i := mul_nonneg longInjective_weight_pos.le hζ.le
  have hδU : longInjectiveDelta n i≤W*(n:ℝ)^(-longInjectiveGamma) :=
    mul_le_mul_of_nonneg_left hζU longInjective_weight_pos.le
  rw [Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (show 0≤Real.log (n:ℝ) by linarith),abs_of_nonneg (Real.rpow_nonneg hx.le _)] at hSm
  have hDL : longInjectiveDelta n i*Real.log (n:ℝ)≤1/128 := by
    refine (mul_le_mul_of_nonneg_right hδU (by linarith)).trans ?_
    refine (mul_le_mul_of_nonneg_left hSm (mul_nonneg longInjective_weight_pos.le (Real.rpow_nonneg hx.le _))).trans_eq ?_
    rw [Real.rpow_neg hx.le]
    have hW0 : W≠0 := longInjective_weight_pos.ne'
    field_simp [hW0, (Real.rpow_pos_of_pos hx longInjectiveGamma).ne']
    ring
  refine ⟨⟨hd,?_⟩,by unfold longInjectiveDegreeThreshold; positivity,?_,?_⟩
  · have hh := mul_le_mul_of_nonneg_left hLog hd
    linarith only [hh,hDL]
  · unfold longInjectiveDegreeThreshold
    have hh := mul_le_mul_of_nonneg_left hDL (show 0≤128*(n:ℝ) by positivity)
    calc
      _ = (128*(n:ℝ))*(longInjectiveDelta n i*Real.log (n:ℝ)) := by ring
      _ ≤ _ := hh.trans_eq (by ring)
  · have hLo := longInjective_degree_exp_lower hn hi hLog
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show
      -sharedBFLp n i*(longInjectiveDegreeThreshold n i)^2/(144*(2*(n:ℝ)))≤
        -(n:ℝ)^(2*longInjectiveSlack)/288 by simpa only [neg_mul,neg_div] using neg_le_neg hLo)) (by positivity)).trans ?_
    rw [show (1:ℝ)/2-2*(1/4-longInjectiveSlack)=2*longInjectiveSlack by ring] at hExp
    exact hExp

end
end JSP960.TrueFourCycle

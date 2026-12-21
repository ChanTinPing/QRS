module

public import CriticalQueryTrueResidualSimplePathsNativePoolWindow
public import TerminalDegreeNativeLimits
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset Filter CriticalQuery CriticalQuery.FixedSample
open TerminalInvariants RemovalProcess BookJointSurvival BookPrivateCavity
open BookSingleSurvival.IntegerCut BookJointSurvival.Timeline
open BookPrivateCavity.SameM BookSingleSurvival.OffPathEnvelope CodegreeMomentAssembly
open scoped Topology
noncomputable section

def nativeP3Trials (D : ℝ) : ℕ := 3*⌈D⌉₊*nativeDegreeTrials D

def nativeP3History (D : ℝ) : ℕ := 3*nativeP3Trials D*((3*nativeDegreeJ D+3)*(2*nativeDegreeMenu D))

theorem native_p3_history_le {D : ℝ} (hD : 1≤D) :
    (nativeP3History D:ℝ)≤1296*D^15 := by
  have e : nativeP3History D=9*⌈D⌉₊*nativeDegreeHistory D := by
    unfold nativeP3History nativeP3Trials nativeDegreeHistory
    ring
  have hceil : (⌈D⌉₊:ℝ)≤2*D := by
    have h := Nat.ceil_lt_add_one (by linarith : 0≤D)
    linarith
  rw [e]
  push_cast
  calc
    _ ≤ 9*(2*D)*(72*D^14) := by gcongr; exact (native_degree_plan_counts hD).2.2
    _ = _ := by ring

private theorem power_drop {x : ℝ} (hx : 1≤x) {a b : ℕ} (hab : a+1≤b) :
    x^a * (x^b)⁻¹ ≤ x⁻¹ := by
  have hp : 0<x := by linarith
  rw [←div_eq_mul_inv]
  apply (div_le_iff₀ (pow_pos hp _)).mpr
  rw [←div_eq_inv_mul]
  apply (le_div_iff₀ hp).mpr
  rw [←pow_succ]
  exact pow_le_pow_right₀ hx hab

theorem native_degree_plan_counts {D : ℝ} (hD : 1≤D) :
    D^11≤nativeDegreeJ D ∧ D^2≤nativeDegreeTrials D ∧
    (nativeDegreeHistory D:ℝ)≤72*D^14 := by
  have h0 : 0≤D := by linarith
  have hJ : D^11≤nativeDegreeJ D := Nat.le_ceil _
  have hR : D^2≤nativeDegreeTrials D := Nat.le_ceil _
  refine ⟨hJ,hR,?_⟩
  have hJ' : ((nativeDegreeJ D:ℝ)+1)≤3*D^11 := by
    have a : (nativeDegreeJ D:ℝ)<D^11+1 := Nat.ceil_lt_add_one (pow_nonneg h0 _)
    have b : 1≤D^11 := one_le_pow₀ hD
    linarith
  have hR' : (nativeDegreeTrials D:ℝ)≤2*D^2 := by
    have a : (nativeDegreeTrials D:ℝ)<D^2+1 := Nat.ceil_lt_add_one (pow_nonneg h0 _)
    have b : 1≤D^2 := one_le_pow₀ hD
    linarith
  have hM : (nativeDegreeMenu D:ℝ)≤2*D := Nat.floor_le (by positivity)
  unfold nativeDegreeHistory
  push_cast
  calc
    3*(nativeDegreeTrials D:ℝ)*(((nativeDegreeJ D:ℝ)+1)*(2*(nativeDegreeMenu D:ℝ)))
      ≤ 3*(2*D^2)*((3*D^11)*(2*(2*D))) := by gcongr
    _ = 72*D^14 := by ring


private theorem mixed_drop {x D : ℝ} (hx : 1≤x) (hD : 0≤D)
    (hhi : D≤4*x^2) {t a : ℕ} (ha : t+2*a+1≤100) :
    x^t * D^a * (x^100)⁻¹ ≤ (4:ℝ)^a * x⁻¹ := by
  have hpow : D^a ≤ (4:ℝ)^a*x^(2*a) := by
    calc
      D^a ≤ (4*x^2)^a := pow_le_pow_left₀ hD hhi _
      _ = _ := by rw [mul_pow, pow_mul]
  calc
    x^t*D^a*(x^100)⁻¹ ≤ x^t*((4:ℝ)^a*x^(2*a))*(x^100)⁻¹ := by gcongr
    _ = (4:ℝ)^a*(x^(t+2*a)*(x^100)⁻¹) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (power_drop hx ha) (by positivity)

private theorem inverse_drop {x D : ℝ} (hx : 1≤x) (hlo : x^2≤D)
    {t a : ℕ} (ha : t+1≤2*a) :
    x^t*(D^a)⁻¹ ≤ x⁻¹ := by
  have hx0 : 0<x := by linarith
  have hD0 : 0<D := (pow_pos hx0 _).trans_le hlo
  have hi : (D^a)⁻¹ ≤ (x^(2*a))⁻¹ := by
    apply (inv_le_inv₀ (pow_pos hD0 _) (pow_pos hx0 _)).mpr
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hx0.le _) hlo _
  exact (mul_le_mul_of_nonneg_left hi (pow_nonneg hx0.le _)).trans (power_drop hx ha)

private theorem cancel_inv_pow {D : ℝ} (hD : D ≠ 0) (a b : ℕ) :
    D^a * (D^(a+b))⁻¹ = (D^b)⁻¹ := by
  rw [pow_add, mul_inv_rev]
  have h : D^a ≠ 0 := pow_ne_zero _ hD
  field_simp
  ring


def nativeP3AbortConstant : ℝ :=
  41472*4^19 + 24*3^7 + (2592*p3AbortConstant 50*3^27)*(2*4^30+1) +
    31104*54^150*3^7*(4^25+1)

set_option maxHeartbeats 1400000 in
theorem native_p3_abort_bound {N : ℕ} {σ D d x : ℝ}
    (hx : 1≤x) (hlo : x^2≤D) (hhi : D≤4*x^2)
    (hp : 0≤t4CutP N) (hp' : t4CutP N≤(x^100)⁻¹)
    (hσ : (N:ℝ)^σ≤x) (hd : x^100≤d) (hd' : x^100≤(N:ℝ)*t4CutP N/2) :
    8*D^3*p3AbortCost N 50 (nativeDegreeJ D) (nativeDegreeMenu D) (nativeP3History D) d σ D
      ≤ nativeP3AbortConstant*x⁻¹ := by
  have hx0 : 0<x := by linarith
  have hD : 1≤D := (one_le_pow₀ hx).trans hlo
  have hD0 : 0<D := by linarith
  have hd0 : 0<d := (pow_pos hx0 _).trans_le hd
  have hd0' : 0<(N:ℝ)*t4CutP N/2 := (pow_pos hx0 _).trans_le hd'
  have hs : scale D≤3*D := by unfold scale; linarith
  have hs0 : 0≤scale D := (scale_pos hD0.le).le
  have hJ : D^11≤(nativeDegreeJ D:ℝ)+1 := by linarith [(native_degree_plan_counts hD).1]
  have hR := native_p3_history_le hD
  have hM : (nativeDegreeMenu D:ℝ)≤2*D := Nat.floor_le (by positivity)
  have hiD : d⁻¹ ≤ (x^100)⁻¹ := (inv_le_inv₀ hd0 (pow_pos hx0 _)).mpr hd
  have hiD' : 2/((N:ℝ)*t4CutP N) ≤ (x^100)⁻¹ := by
    have h := (inv_le_inv₀ hd0' (pow_pos hx0 _)).mpr hd'
    rwa [inv_div] at h
  have hiJ : ((nativeDegreeJ D:ℝ)+1)⁻¹≤(D^11)⁻¹ :=
    (inv_le_inv₀ (by positivity) (pow_pos hD0 _)).mpr hJ
  have hm19 : D^19*(x^100)⁻¹ ≤ (4:ℝ)^19*x⁻¹ := by
    simpa only [pow_zero,one_mul] using mixed_drop hx hD0.le hhi (t:=0) (a:=19) (by decide)
  have hm30 : x*D^30*(x^100)⁻¹ ≤ (4:ℝ)^30*x⁻¹ := by
    simpa only [pow_one] using mixed_drop hx hD0.le hhi (t:=1) (a:=30) (by decide)
  have hm25 : x*D^25*(x^100)⁻¹ ≤ (4:ℝ)^25*x⁻¹ := by
    simpa only [pow_one] using mixed_drop hx hD0.le hhi (t:=1) (a:=25) (by decide)
  have hD1 : D⁻¹≤x⁻¹ := by
    simpa only [pow_zero,one_mul,pow_one] using inverse_drop hx hlo (t:=0) (a:=1) (by decide)
  have hD20 : x*(D^20)⁻¹ ≤ x⁻¹ := by
    simpa only [pow_one] using inverse_drop hx hlo (t:=1) (a:=20) (by decide)
  have hD25 : x*(D^25)⁻¹ ≤ x⁻¹ := by
    simpa only [pow_one] using inverse_drop hx hlo (t:=1) (a:=25) (by decide)
  have h1 : 8*D^3*(2*(nativeDegreeMenu D:ℝ)*nativeP3History D/d)≤(41472*4^19)*x⁻¹ := by
    calc
      _ ≤ 8*D^3*(2*(2*D)*(1296*D^15)*(x^100)⁻¹) := by rw [div_eq_mul_inv]; gcongr
      _ = 41472*(D^19*(x^100)⁻¹) := by ring
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hm19 (by positivity : 0≤(41472:ℝ))
  have h2 : 8*D^3*(3*((scale D)^7/((nativeDegreeJ D:ℝ)+1)))≤(24*3^7)*x⁻¹ := by
    calc
      _ ≤ 8*D^3*(3*((3*D)^7*(D^11)⁻¹)) := by rw [div_eq_mul_inv]; gcongr
      _ = (24*3^7)*(D^10*(D^11)⁻¹) := by ring
      _ = (24*3^7)*D⁻¹ := by
        rw [show D^11=D^(10+1:ℕ) from rfl,cancel_inv_pow hD0.ne' 10 1,pow_one]
      _ ≤ _ := by gcongr
  have hK : 0≤p3AbortConstant 50 := by unfold p3AbortConstant; positivity
  have h3 : 8*D^3*p3InternalCost N 50 σ D≤(2592*p3AbortConstant 50*3^27)*(2*4^30+1)*x⁻¹ := by
    unfold p3InternalCost
    calc
      _ ≤ 8*D^3*(3^2*(36*p3AbortConstant 50*x*(2*(x^100)⁻¹+(D^50)⁻¹)*(3*D)^27)) := by gcongr
      _ = (2592*p3AbortConstant 50*3^27)*(2*(x*D^30*(x^100)⁻¹)+x*(D^30*(D^50)⁻¹)) := by ring
      _ = (2592*p3AbortConstant 50*3^27)*(2*(x*D^30*(x^100)⁻¹)+x*(D^20)⁻¹) := by
        rw [cancel_inv_pow hD0.ne' 30 20]
      _ ≤ (2592*p3AbortConstant 50*3^27)*(2*((4:ℝ)^30*x⁻¹)+x⁻¹) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_left hm30 (by positivity)) hD20
      _ = _ := by ring
  have h4 : 8*D^3*(3*(nativeP3History D:ℝ)*p3ExternalCost N 50 σ D)
      ≤ (31104*54^150*3^7*(4^25+1))*x⁻¹ := by
    unfold p3ExternalCost
    calc
      _ ≤ 8*D^3*(3*(1296*D^15)*((54:ℝ)^150*x*((x^100)⁻¹+(D^50)⁻¹)*(3*D)^7)) := by
        norm_num only [show (4+50:ℝ)=54 by norm_num]
        gcongr
      _ = (31104*54^150*3^7)*(x*D^25*(x^100)⁻¹+x*(D^25*(D^50)⁻¹)) := by ring
      _ = (31104*54^150*3^7)*(x*D^25*(x^100)⁻¹+x*(D^25)⁻¹) := by
        rw [cancel_inv_pow hD0.ne' 25 25]
      _ ≤ (31104*54^150*3^7)*((4:ℝ)^25*x⁻¹+x⁻¹) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add hm25 hD25
      _ = _ := by ring
  unfold p3AbortCost nativeP3AbortConstant
  linarith
theorem native_p3_actual_cut_margin {a : ℝ} (ha : 0<a)
    (haη : a≤sharedCutEta) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℝ, (N:ℝ)^2*(t4CutP N)^3/2≤d →
      4*(3*(N:ℝ)^(-a/4))*(benchmark (lowerCommonD N) 1)^3 +
        p3AbortCost N 50 (nativeDegreeJ (lowerCommonD N)) (nativeDegreeMenu (lowerCommonD N))
          (nativeP3History (lowerCommonD N)) d (sharedCutEta/2) (lowerCommonD N)
      < (N:ℝ)^(-a/8)*(benchmark (lowerCommonD N) 1)^3 := by
  let η := sharedCutEta
  have hη : 0<η := sharedCutEta_lower_admissible.1
  have hsmall : 101*η<(1:ℝ)/2 := by norm_num [η,sharedCutEta]
  have hη' : η≤1/2 := by linarith
  have hPevent := eventual_const_rpow_absorption (c:=2)
    (show η-1/2 < -(100*η) by linarith)
  have hdevent := eventual_const_rpow_absorption (c:=2)
    (show 100*η < 1+(η-1/2) by linarith)
  have hc₁ := eventual_const_rpow_absorption (c:=48)
    (show -a/4 < -a/8 by linarith)
  have hc₂ := eventual_const_rpow_absorption (c:=4*nativeP3AbortConstant)
    (show -η < -a/8 by linarith)
  filter_upwards [eventually_ge_atTop (12:ℕ),hPevent,hdevent,hc₁,hc₂] with N hN hpE hdE hc1 hc2
  intro d hd
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hN1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  let x := (N:ℝ)^η
  let D := lowerCommonD N
  let q := benchmark D 1
  obtain ⟨hpl,hpu,hDl,hDu⟩ := integer_cut_polynomial_corridor hη.le hη' hN
  have hx : 1≤x := Real.one_le_rpow hN1 hη.le
  have hx0 : 0<x := by linarith
  have hx2 : x^2=(N:ℝ)^(2*η) := by
    rw [←Real.rpow_mul_natCast hN0.le]; congr 1; push_cast; ring
  have hx100 : x^100=(N:ℝ)^(100*η) := by
    rw [←Real.rpow_mul_natCast hN0.le]; congr 1; push_cast; ring
  have hlo : x^2≤D := hx2 ▸ hDl
  have hhi : D≤4*x^2 := hDu
  have hD : 1≤D := (one_le_pow₀ hx).trans hlo
  have hD0 : 0<D := by linarith
  have hp0 : 0≤t4CutP N := (Real.rpow_nonneg hN0.le _).trans hpl
  have hp1 : t4CutP N≤(x^100)⁻¹ := by
    rw [hx100,←Real.rpow_neg hN0.le]
    change actualFraction η N≤_
    have hpu' : actualFraction η N≤2*(N:ℝ)^(η-1/2) := by
      rw [Real.rpow_sub hN0, ←mul_div_assoc]
      exact hpu
    exact hpu'.trans hpE
  have hd1 : x^100≤(N:ℝ)*t4CutP N/2 := by
    calc
      x^100 ≤ (N:ℝ)*polynomialTarget η N/2 := by
        apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
        rw [hx100,mul_comm,polynomialTarget]
        simpa only [Real.rpow_add hN0,Real.rpow_one] using hdE
      _ ≤ (N:ℝ)*t4CutP N/2 := by
        gcongr
        exact hpl
  have hσ : (N:ℝ)^(η/2)≤x := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hd2 : x^100≤d := by
    refine hd1.trans ?_
    have hDD : 1≤(N:ℝ)*(t4CutP N)^2 :=  hD
    calc
      (N:ℝ)*t4CutP N/2 = (N:ℝ)*t4CutP N/2*1 := by ring
      _ ≤ (N:ℝ)*t4CutP N/2*((N:ℝ)*(t4CutP N)^2) := mul_le_mul_of_nonneg_left hDD (by positivity)
      _ = (N:ℝ)^2*(t4CutP N)^3/2 := by ring
      _ ≤ d := hd
  have hab := native_p3_abort_bound hx hlo hhi hp0 hp1 hσ hd2 hd1
  have hq0 : 0<q := benchmark_pos hD0.le (by positivity)
  have hq1 : 1≤(8*D^3)*q^3 := by
    have b := mul_le_mul_of_nonneg_left (native_degree_benchmark_lower hD) (by positivity : 0≤2*D)
    have hb : 1≤(2*D)*q := by
      simpa only [mul_inv_cancel₀ (by positivity : (2*D) ≠ 0)] using b
    have hb3 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hb 3
    nlinarith only [hb3]
  let C := p3AbortCost N 50 (nativeDegreeJ D) (nativeDegreeMenu D) (nativeP3History D) d (η/2) D
  have hC : 0≤C := by
    have hd0 : 0≤d := (pow_nonneg hx0.le 100).trans hd2
    have hD0' := hD0.le
    have hσ' : 0≤(N:ℝ)^(η/2) := Real.rpow_nonneg hN0.le _
    unfold C p3AbortCost p3InternalCost p3ExternalCost p3AbortConstant scale
    positivity
  have hB : C≤nativeP3AbortConstant*x⁻¹*q^3 := by
    calc
      C ≤ (8*D^3)*C*q^3 := by
        have hh := mul_le_mul_of_nonneg_right hq1 hC
        nlinarith only [hh]
      _ ≤ _ := mul_le_mul_of_nonneg_right hab (pow_nonneg hq0.le 3)
  have hB' : C≤(N:ℝ)^(-a/8)*q^3/4 := by
    rw [show x⁻¹=(N:ℝ)^(-η) by exact (Real.rpow_neg hN0.le _).symm] at hB
    nlinarith only [hB,mul_le_mul_of_nonneg_right hc2 (pow_nonneg hq0.le 3)]
  have hh := mul_le_mul_of_nonneg_right hc1 (pow_nonneg hq0.le 3)
  change 4*(3*(N:ℝ)^(-a/4))*q^3+C<(N:ℝ)^(-a/8)*q^3
  have hPos : 0<(N:ℝ)^(-a/8)*q^3 := by positivity
  nlinarith only [hB',hh,hPos]

theorem native_p3_trials_compare {D : ℝ} (hD : 1≤D) :
    (nativeDegreeTrials D:ℝ)*benchmark D 1 ≤ (nativeP3Trials D:ℝ)*(benchmark D 1)^3 := by
  let q := benchmark D 1
  have hD0 : 0≤D := by linarith
  have hq : 0<q := benchmark_pos hD0 (by norm_num)
  have hqsq : q^2=(1+2*D)⁻¹ := by
    dsimp [q,benchmark]
    rw [mul_one,inv_pow,Real.sq_sqrt (by positivity)]
  have hceil : D≤(⌈D⌉₊:ℝ) := Nat.le_ceil _
  have hh : 1≤(3*(⌈D⌉₊:ℝ))*q^2 := by
    rw [hqsq,←div_eq_mul_inv,one_le_div (by positivity)]
    linarith
  unfold nativeP3Trials
  push_cast
  have h := mul_le_mul_of_nonneg_right hh (show 0≤(nativeDegreeTrials D:ℝ)*q by positivity)
  change (nativeDegreeTrials D:ℝ)*q ≤ 3*(⌈D⌉₊:ℝ)*(nativeDegreeTrials D:ℝ)*q^3
  nlinarith only [h]

theorem native_p3_actual_cut_tail {a : ℝ} (haη : a≤sharedCutEta) (k : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      (N:ℝ)^2*4*Real.exp (-((nativeP3Trials (lowerCommonD N):ℝ)*
        (benchmark (lowerCommonD N) 1)^3*((N:ℝ)^(-a/8))^2/16))≤(N:ℝ)^(-k) := by
  filter_upwards [native_degree_actual_cut_tail haη (k+1),native_degree_actual_cut_base,
    eventually_ge_atTop (1:ℕ)] with N h hD hn
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have h₀ := mul_le_mul_of_nonneg_right (native_p3_trials_compare hD.1)
    (sq_nonneg ((N:ℝ)^(-a/8)))
  have h₁ := Real.exp_le_exp.mpr (show -((nativeP3Trials (lowerCommonD N):ℝ)*
      (benchmark (lowerCommonD N) 1)^3*((N:ℝ)^(-a/8))^2/16)≤
    -((nativeDegreeTrials (lowerCommonD N):ℝ)*benchmark (lowerCommonD N) 1*((N:ℝ)^(-a/8))^2/16)
    by linarith only [h₀])
  calc
    _ ≤ (N:ℝ)*(4*(N:ℝ)*Real.exp (-((nativeDegreeTrials (lowerCommonD N):ℝ)*
        benchmark (lowerCommonD N) 1*((N:ℝ)^(-a/8))^2/16))) := by
      rw [show (N:ℝ)^2*4=(N:ℝ)*(4*(N:ℝ)) by ring, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (by positivity)) hn0.le
    _ ≤ (N:ℝ)*(N:ℝ)^(-(k+1)) := mul_le_mul_of_nonneg_left h hn0.le
    _ = _ := by
      conv_lhs => lhs; rw [←Real.rpow_one (N:ℝ)]
      rw [←Real.rpow_add hn0]; congr 1; ring

end
end JSP960.TerminalDegreeAdaptive.ManySpines


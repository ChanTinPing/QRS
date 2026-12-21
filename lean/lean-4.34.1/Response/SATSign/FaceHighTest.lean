module

public import Response.SATSign.FaceHighBinomial
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset Filter
open Response.ER (UnitInterval Law)
open Response.SAT

def RegularArm (P : Law) : Prop :=
  (∀ᵐ u ∂P.toMeasure,0<u.val) ∧ Integrable invValue P.toMeasure

theorem armMobius_price {P Q : Law} (hp : RegularArm P) (hq : RegularArm Q)
    {x : ℝ} (hx : x∈Ico (0:ℝ) 1) (N : ℕ) (C : ℕ→ℝ) :
    |(∫ u, (∑ j∈range (N+1),C j*(armMobius x u)^j) ∂P.toMeasure)-
      (∫ u, (∑ j∈range (N+1),C j*(armMobius x u)^j) ∂Q.toMeasure)|≤
      Real.sqrt (∑ j∈range (N+1),(j:ℝ)*(C j)^2)*Real.sqrt (realReadDist P Q armHit) := by
  let g (u : UnitInterval) := (1-x)*u.val
  have hIC (R : Law) (h : RegularArm R) :
      Integrable (fun u=>(g u)⁻¹) R.toMeasure := by
    simp only [g,mul_inv]
    exact h.2.const_mul _
  have hGood (R : Law) (h : RegularArm R) :
      ∀ᵐ u ∂R.toMeasure,0<g u ∧ g u≤1-|armMobius x u| := by
    filter_upwards [h.1] with u hu
    exact ⟨mul_pos (sub_pos.2 hx.2) hu,armMobius_absCost hx u⟩
  have ha (R : Law) : ∀ᵐ u ∂R.toMeasure,|armMobius x u|≤1 :=
    Eventually.of_forall fun u=>by linarith only [armMobius_absCost hx u,mul_nonneg (sub_nonneg.2 hx.2.le) u.property.1]
  have hS := (realRead_dist_quad P Q (armMobius x) (armMobius_meas x)
    (hIC P hp) (hIC Q hq) (hGood P hp) (hGood Q hq)).summable
  rw [← armMobius_isometry P Q hx hp.1 hq.1 hp.2 hq.2]
  exact highRead_poly_price P Q (armMobius_meas x) (ha P) (ha Q) hS N C

theorem armBin_expand (u v z : ℝ) (N : ℕ) :
    (u*z+v)^N=∑ j∈range (N+1),armBin u v N j*z^j := by
  rw [add_pow]
  exact sum_congr rfl fun j _=>by unfold armBin; rw [mul_pow]; ring

noncomputable def highPriceTest (t : ℕ) (a b : UnitInterval) : ℝ :=
  highCommonK a b*highCommonV a b^t

theorem highPriceTest_first {P Q : Law} (hp : RegularArm P) (hq : RegularArm Q)
    (a : UnitInterval) (ha : 0<a.val) (t : ℕ) :
    |(∫ b,highPriceTest t a b ∂P.toMeasure)-(∫ b,highPriceTest t a b ∂Q.toMeasure)|≤
      a.val*Real.sqrt (2*t+1:ℝ)*Real.sqrt (realReadDist P Q armHit) := by
  let x := 1-a.val
  have hx : x∈Ico (0:ℝ) 1 := ⟨sub_nonneg.2 a.property.2,by unfold x; linarith⟩
  let u := 1/(1+x)
  let v := x/(1+x)
  have hDen : 0<1+x := by linarith only [hx.1]
  have hu : 0≤u := div_nonneg zero_le_one hDen.le
  have hv : 0≤v := div_nonneg hx.1 (by linarith only [hx.1])
  have huv : u+v=1 := by unfold u v; rw [← add_div,div_self hDen.ne']
  let C (j : ℕ) := armBin u v t j-armBin u v (t+1) j
  have hm (b : UnitInterval) : highCommonV a b=u*armMobius x b+v := by
    have hw := warning_surv_sum_pos a.property b.property (.inl ha)
    have hD := armMobius_denom hx b
    have hE : 0<1+x := by linarith only [hx.1]
    unfold highCommonV u v
    rw [show W a.val b.val=1-x*armHit b by unfold W x armHit; ring]
    have hA : a.val=1-x := by unfold x; ring
    unfold armMobius
    rw [hA]
    field_simp [hD.ne',hE.ne']
    unfold armHit
    ring
  have hk (b : UnitInterval) : highCommonK a b=a.val*(1-highCommonV a b) := by
    have hw := warning_surv_sum_pos a.property b.property (.inl ha)
    have hW : W a.val b.val≠0 := hw.ne'
    unfold highCommonK highCommonV
    apply (div_eq_iff hW).2
    rw [mul_assoc,sub_mul,one_mul,div_mul_cancel₀ _ hW]
    unfold W
    ring
  have hE (b : UnitInterval) : highPriceTest t a b=
      a.val*(∑ j∈range (t+2), C j*(armMobius x b)^j) := by
    unfold highPriceTest
    rw [hk,show a.val*(1-highCommonV a b)*highCommonV a b^t=
      a.val*(highCommonV a b^t-highCommonV a b^(t+1)) by rw [pow_succ]; ring,
      hm,armBin_expand,armBin_expand]
    congr 1
    rw [← show (∑ j∈range (t+2),armBin u v t j*armMobius x b^j)=
        ∑ j∈range (t+1),armBin u v t j*armMobius x b^j by
      rw [show t+2=(t+1)+1 by omega,sum_range_succ]
      simp [armBin]]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _=>by unfold C; ring
  simp only [hE,integral_const_mul,← mul_sub,abs_mul,abs_of_nonneg a.property.1]
  have H := (armMobius_price hp hq hx (t+1) C).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (armBin_difference_norm hu hv huv t)) (Real.sqrt_nonneg _))
  exact (mul_le_mul_of_nonneg_left H a.property.1).trans_eq (by ring)

theorem highPriceTest_second {P Q : Law} (hp : RegularArm P) (hq : RegularArm Q)
    (b : UnitInterval) (hb : 0<b.val) {t : ℕ} (ht : 1≤t) :
    |(∫ a,highPriceTest t a b ∂P.toMeasure)-(∫ a,highPriceTest t a b ∂Q.toMeasure)|≤
      (2/Real.sqrt ((t:ℝ)+1))*Real.sqrt (realReadDist P Q armHit) := by
  let x := 1-b.val
  have hx : x∈Ico (0:ℝ) 1 := ⟨sub_nonneg.2 b.property.2,by unfold x; linarith⟩
  by_cases hz : x=0
  · have he (a : UnitInterval) : highPriceTest t a b=0 := by
      unfold highPriceTest highCommonV
      change _*(a.val*x/W a.val b.val)^t=0
      simp [hz,zero_pow (show t≠0 by omega)]
    simp only [he,integral_zero,sub_self,abs_zero]
    positivity
  have hx0 : 0<x := lt_of_le_of_ne hx.1 (Ne.symm hz)
  let r := 2*x/(1+x)
  have hr : r∈Icc (0:ℝ) 1 := ⟨by unfold r; positivity,(div_le_one (by linarith only [hx.1] : 0<1+x)).2 (by linarith only [hx.2])⟩
  let C (j : ℕ) := armBin (1/2) (1/2) (t+1) j*(-1)^j
  have hm (a : UnitInterval) : highCommonV a b=r*((1/2)*(-armMobius x a)+1/2) := by
    have hD := armMobius_denom hx a
    have hE : 0<1+x := by linarith only [hx.1]
    unfold highCommonV r armMobius
    change a.val*x/W a.val b.val=_
    rw [show W a.val b.val=1-x*armHit a by unfold W x armHit; ring]
    have hA : a.val=1-armHit a := by unfold armHit; ring
    rw [hA]
    have hJ : 1-(armHit a-x)/(1-x*armHit a)=(1+x)*(1-armHit a)/(1-x*armHit a) := by
      apply (eq_div_iff hD.ne').2
      rw [sub_mul,one_mul,div_mul_cancel₀ _ hD.ne']
      ring
    rw [show (1/2)*(-((armHit a-x)/(1-x*armHit a)))+1/2=
      (1-(armHit a-x)/(1-x*armHit a))/2 by ring,hJ]
    field_simp [hD.ne',hE.ne']
  have hk (a : UnitInterval) : highCommonK a b=(b.val/x)*highCommonV a b := by
    unfold highCommonK highCommonV
    change _=b.val/x*(a.val*x/W a.val b.val)
    have hw := warning_surv_sum_pos a.property b.property (.inr hb)
    field_simp [hz,hw.ne']
  let c := 2*(1-r)*r^t
  have hc : 0≤c := mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 hr.2)) (pow_nonneg hr.1 _)
  have hC : b.val/x*r^(t+1)=c := by
    have he : b.val/x*r=2*(1-r) := by
      unfold r
      have hX : 0<1+x := by linarith only [hx.1]
      field_simp [hz,hX.ne']
      unfold x
      ring
    unfold c
    rw [pow_succ',← mul_assoc,he]
  have hE (a : UnitInterval) : highPriceTest t a b=
      c*(∑ j∈range (t+2),C j*(armMobius x a)^j) := by
    unfold highPriceTest
    rw [hk,mul_assoc,← pow_succ',hm,mul_pow,← mul_assoc,hC,armBin_expand]
    congr 1
    refine sum_congr rfl fun j _=>?_ 
    unfold C
    rw [show -armMobius x a=(-1)*armMobius x a by ring,mul_pow]
    ring
  have hn : (∑ j∈range (t+2),(j:ℝ)*(C j)^2)≤(t:ℝ)+1 := by
    have hE (j : ℕ) : (C j)^2=(armBin (1/2) (1/2) (t+1) j)^2 := by
      unfold C
      rw [mul_pow,← pow_mul, show j*2=2*j by omega, pow_mul]
      norm_num
    simp only [hE]
    exact_mod_cast armBin_norm (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1:ℝ)/2+1/2=1) (t+1)
  have hsum : ((t:ℝ)+1)*((1-r)*r^t)≤1 := by
    have hE : ((t:ℝ)+1)*r^t≤∑ j∈range (t+1),r^j := by
      simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ] using
        (sum_le_sum (s:=range (t+1)) (f:=fun _=>r^t) (g:=fun j=>r^j) fun j hj=>
          pow_le_pow_of_le_one hr.1 hr.2 (Nat.le_of_lt_succ (mem_range.mp hj)))
    have H := mul_le_mul_of_nonneg_right hE (sub_nonneg.2 hr.2)
    by_cases hr' : r=1
    · simp [hr']
    have hG : (∑ j∈range (t+1),r^j)*(1-r)=1-r^(t+1) := by
      rw [geom_sum_eq hr',show 1-r=-(r-1) by ring]
      have hD : r-1≠0 := sub_ne_zero.2 hr'
      field_simp [hD]
      ring
    rw [hG] at H
    nlinarith only [H,pow_nonneg hr.1 (t+1)]
  have hSr : 0<Real.sqrt ((t:ℝ)+1) := by positivity
  have hcm : c*Real.sqrt ((t:ℝ)+1)≤2/Real.sqrt ((t:ℝ)+1) := by
    apply (le_div_iff₀ hSr).2
    rw [mul_assoc,← pow_two,Real.sq_sqrt (by positivity)]
    unfold c
    nlinarith only [hsum]
  simp only [hE,integral_const_mul,← mul_sub,abs_mul,abs_of_nonneg hc]
  have H := (armMobius_price hp hq hx (t+1) C).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hn) (Real.sqrt_nonneg _))
  exact ((mul_le_mul_of_nonneg_left H hc).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right hcm (Real.sqrt_nonneg _))

end Response.SATSign

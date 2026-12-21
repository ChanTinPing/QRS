module

public import SATNullSchurBasis
@[expose] public section

/-! Sharper direct actual order-three tail; only one arm mean is needed. -/

noncomputable section
namespace Response.SATSign.DotSchur
open Set MeasureTheory Response.SAT
open Response.ER (UnitInterval)

private theorem pThree_slope {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    nullSchurP₃ b ≤ nullSchurP₃ a + 1.16*(b-a) := by
  have hb₀ := ha.trans hab
  have hF : 0 ≤ 52*(a+b)-11*(a^2+a*b+b^2) := by
    have ha₂ : a*a≤a := mul_le_of_le_one_right ha (hab.trans hb)
    have hab₂ : a*b≤a := mul_le_of_le_one_right ha hb
    have hb₂ : b*b≤b := mul_le_of_le_one_right hb₀ hb
    nlinarith only [ha, hb₀, ha₂, hab₂, hb₂]
  unfold nullSchurP₃
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab) hF]

set_option maxHeartbeats 400000 in
theorem third_read_pointwise {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1)
    (a b : UnitInterval) (hb : 0 < b.val) :
    nullSchurThreeRead q (report a b).val (report b a).val ≤ 0.2651 + 1.16*q*a.val := by
  let A := a.val
  let B := b.val
  let U := (report a b).val
  let V := (report b a).val
  let D := 1-(1-q)*V
  let z := (1-V)/D
  let u := q*(1-U)/D
  have hAB : 0 < W A B := by rw [show W A B = W B A by unfold W; ring]; exact W_pos hb a.property.1 a.property.2
  have hU : U ∈ Icc (0:ℝ) 1 := (report a b).property
  have hV : V ∈ Icc (0:ℝ) 1 := (report b a).property
  have hVr : 1-V=B/W A B := by
    change 1-((1-B)*A)/W B A = B/W A B
    rw [show W B A = W A B by unfold W; ring]
    field_simp [hAB.ne']
    unfold W
    ring
  have hUV : 1-U-V=A*(1-V) := by
    change 1-((1-A)*B)/W A B-((1-B)*A)/W B A=A*(1-((1-B)*A)/W B A)
    rw [show W B A = W A B by unfold W; ring]
    field_simp [hAB.ne']
    unfold W
    ring
  have hVlt : V < 1 := by
    apply sub_pos.mp
    rw [hVr]
    exact div_pos hb hAB
  have hD : 1-V≤D := by unfold D; nlinarith only [mul_nonneg hq.1 hV.1]
  have hD₀ : 0<D := (sub_pos.mpr hVlt).trans_le hD
  have hz : z∈Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hV.2) hD₀.le,(div_le_one hD₀).mpr hD⟩
  have hqD : q≤D := by unfold D; nlinarith only [mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr hV.2)]
  have hu : u≤1 := (div_le_one hD₀).mpr ((mul_le_of_le_one_right hq.1 (sub_le_self _ hU.1)).trans hqD)
  have hEq : u-(1-z)=q*A*z := by
    unfold u z
    field_simp [hD₀.ne']
    unfold D
    nlinarith only [congrArg (fun x : ℝ => q*x) hUV]
  have hpre : 1-z≤u := by
    apply sub_nonneg.mp
    rw [hEq]
    exact mul_nonneg (mul_nonneg hq.1 a.property.1) hz.1
  have hraw := mul_le_mul_of_nonneg_left (pThree_slope (sub_nonneg.mpr hz.2) hpre hu) (pow_nonneg hz.1 3)
  have hstep : z^3*nullSchurP₃ u ≤ z^3*nullSchurP₃ (1-z) + 1.16*q*A := by
    have hfour := mul_le_mul_of_nonneg_right (pow_le_one₀ hz.1 hz.2 (n:=4)) (mul_nonneg hq.1 a.property.1)
    have hh : z^3*(nullSchurP₃ (1-z)+1.16*(u-(1-z))) =
        z^3*nullSchurP₃ (1-z)+1.16*(z^4*(q*A)) := by rw [hEq]; ring
    rw [hh] at hraw
    linarith only [hraw,hfour]
  let w := z*(1-z)
  have hw₀ : 0≤w := mul_nonneg hz.1 (sub_nonneg.mpr hz.2)
  have hw₁ : w≤0.25 := by unfold w; nlinarith only [sq_nonneg (z-0.5)]
  have hCube : w^3≤0.25*w^2 := by simpa only [pow_succ, mul_comm] using mul_le_mul_of_nonneg_right hw₁ (sq_nonneg w)
  have hpoly : z^3*nullSchurP₃ (1-z)+(1-z)^3*nullSchurP₃ z =
      0.25+0.41*w-2.84*w^2+0.22*w^3 := by unfold nullSchurP₃ w; ring
  have hMax : 0.41*w-2.785*w^2≤0.0151 := by
    nlinarith only [sq_nonneg (557*w-41)]
  change z^3*nullSchurP₃ u+(1-z)^3*nullSchurP₃ z ≤ _
  linarith only [hstep,hpoly,hCube,hMax]

private theorem arm_mean_bound :
    (∫ p : Input, p.1.val ∂nullPriorArms) ≤ 0.31 := by
  let _ : IsProbabilityMeasure nullPriorArms := by unfold nullPriorArms independent; infer_instance
  let A := armPrior SATModel.Boundary.rate SATModel.Boundary.prior
  let F (x : UnitInterval) := x.val
  have hI : Integrable (fun p : Input => F p.1) nullPriorArms :=
    compact_int (continuous_subtypeVal.comp continuous_fst)
  have hJ : Integrable (fun p : Input => F p.2) nullPriorArms :=
    compact_int (continuous_subtypeVal.comp continuous_snd)
  have e₁ : (∫ p : Input, F p.1 ∂nullPriorArms) = ∫ x, F x ∂A.toMeasure := by
    change (∫ p : Input, F p.1 ∂A.toMeasure.prod A.toMeasure) = _
    rw [integral_fun_fst, probReal_univ, one_smul]
  have e₂ : (∫ p : Input, F p.2 ∂nullPriorArms) = ∫ x, F x ∂A.toMeasure := by
    change (∫ p : Input, F p.2 ∂A.toMeasure.prod A.toMeasure) = _
    rw [integral_fun_snd, probReal_univ, one_smul]
  let k : SchurNullBasis := .arm 1 0
  have h := (nullSchurBasisBox_sound k).2
  simp only [k, nullSchurBasisRead, Fin.val_one, Fin.val_zero, pow_one, pow_zero, mul_one, one_mul] at h
  change (orbitScale:ℝ)*(∫ p : Input, (F p.1+F p.2)/2 ∂nullPriorArms) ≤ ((nullSchurBasisBox k).hi:ℝ) at h
  rw [integral_div,integral_add hI hJ,e₁,e₂,← two_mul,mul_div_cancel_left₀ _ (by norm_num)] at h
  have hQ : 100*(nullSchurBasisBox k).hi ≤ 31*orbitScale := by decide +kernel
  have hR : 100*((nullSchurBasisBox k).hi:ℝ) ≤ 31*(orbitScale:ℝ) := by exact_mod_cast hQ
  have hO : 0<(orbitScale:ℝ) := by exact_mod_cast (show 0<orbitScale by decide)
  rw [show (∫ p : Input, p.1.val ∂nullPriorArms) = ∫ x, F x ∂A.toMeasure from e₁]
  apply le_of_mul_le_mul_left (_ : (orbitScale:ℝ)*_ ≤ (orbitScale:ℝ)*0.31) hO
  linarith only [h,hR]

theorem third_response_tail {q : ℝ} (hq : q ∈ Icc (0:ℝ) 0.033) :
    nullSchurThreeResponse q ≤ 0.277 := by
  let F (p : Input) := p.1.val
  let _ : IsProbabilityMeasure nullPriorArms := by unfold nullPriorArms independent; infer_instance
  have hq' : q∈Icc (0:ℝ) 1 := ⟨hq.1, hq.2.trans (by norm_num)⟩
  have hR := nullSchurThreeRead_integrable hq'
  have hF : Integrable F nullPriorArms := compact_int (continuous_subtypeVal.comp continuous_fst)
  have hC : Integrable (fun _ : Input => (0.2651:ℝ)) nullPriorArms := integrable_const _
  have hM := hC.add (hF.const_mul (1.16*q))
  have hB : ∀ᵐ p : Input ∂nullPriorArms, 0 < p.2.val :=
    Measure.quasiMeasurePreserving_snd.ae (SATModel.Boundary.regular.safe_arm SATModel.Boundary.rate).1
  have hE := integral_mono_ae hR hM (hB.mono fun p hp => third_read_pointwise hq' p.1 p.2 hp)
  change nullSchurThreeResponse q ≤ (∫ p : Input, 0.2651+(1.16*q)*F p ∂nullPriorArms) at hE
  rw [integral_add hC (hF.const_mul _), integral_const, probReal_univ, one_smul, integral_const_mul] at hE
  have hp := mul_le_mul_of_nonneg_right arm_mean_bound hq.1
  change nullSchurThreeResponse q ≤ 0.2651+1.16*q*(∫ p : Input, p.1.val ∂nullPriorArms) at hE
  linarith only [hE, hp, hq.2]

end Response.SATSign.DotSchur
#print axioms Response.SATSign.DotSchur.third_read_pointwise
#print axioms Response.SATSign.DotSchur.third_response_tail


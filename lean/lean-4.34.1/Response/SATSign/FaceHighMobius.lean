module

public import Response.SATSign.FaceHighLogMetric
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset Filter
open Response.ER (UnitInterval Law)
open Response.SAT

noncomputable def armHit (u : UnitInterval) : ℝ := 1-u.val

noncomputable def armMobius (x : ℝ) (u : UnitInterval) : ℝ :=
  (armHit u-x)/(1-x*armHit u)

theorem armHit_mem (u : UnitInterval) : armHit u∈Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.2 u.property.2,sub_le_self _ u.property.1⟩

theorem armMobius_denom {x : ℝ} (hx : x∈Ico (0:ℝ) 1) (u : UnitInterval) :
    0<1-x*armHit u :=
  sub_pos.2 ((mul_le_of_le_one_right hx.1 (armHit_mem u).2).trans_lt hx.2)

theorem armMobius_absCost {x : ℝ} (hx : x∈Ico (0:ℝ) 1) (u : UnitInterval) :
    (1-x)*u.val≤1-|armMobius x u| := by
  have hD := armMobius_denom hx u
  rw [le_sub_iff_add_le,← le_sub_iff_add_le',abs_le]
  have hb : 0≤(1-x)*u.val := mul_nonneg (sub_nonneg.2 hx.2.le) u.property.1
  constructor
  · have h : (1-x)*u.val*(1-x*armHit u)≤(1-x)*u.val :=
      mul_le_of_le_one_right hb (sub_le_self _ (mul_nonneg hx.1 (armHit_mem u).1))
    have hk : (1-x)*u.val≤(1-x)*(1+armHit u) := by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.2 hx.2.le)
      linarith only [u.property.2,(armHit_mem u).1]
    unfold armMobius
    apply (le_div_iff₀ hD).2
    nlinarith only [h,hk]
  · have h : (1-x)*u.val*(1-x*armHit u)≤(1-x)*u.val :=
      mul_le_of_le_one_right hb (sub_le_self _ (mul_nonneg hx.1 (armHit_mem u).1))
    have hk : (1-x)*u.val≤(1+x)*(1-armHit u) := by
      dsimp [armHit]
      nlinarith only [mul_nonneg hx.1 u.property.1]
    unfold armMobius
    apply (div_le_iff₀ hD).2
    nlinarith only [h,hk]

theorem armMobius_meas (x : ℝ) : Measurable (armMobius x) := by
  unfold armMobius armHit
  fun_prop

theorem armHit_meas : Measurable armHit := by unfold armHit; fun_prop

noncomputable def armMobiusPin (x : ℝ) (u : UnitInterval) : ℝ := Real.log (1-x*armHit u)

theorem armMobiusPin_int (P : Law) {x : ℝ} (hx : x∈Ico (0:ℝ) 1) :
    Integrable (armMobiusPin x) P.toMeasure := by
  have hc : Continuous (fun u:UnitInterval=>1-x*armHit u) := by unfold armHit; fun_prop
  exact compact_int (hc.log fun u=>(armMobius_denom hx u).ne')

theorem armMobius_log {x : ℝ} (hx : x∈Ico (0:ℝ) 1) {u v : UnitInterval}
    (hu : 0<u.val) :
    realReadLog (armMobius x) (u,v)=
      realReadLog armHit (u,v)+armMobiusPin x u+armMobiusPin x v-Real.log (1-x^2) := by
  let a := armHit u
  let b := armHit v
  have hD := armMobius_denom hx u
  have hE := armMobius_denom hx v
  have hB : 0<1-a*b := by
    have h := mul_le_of_le_one_right (armHit_mem u).1 (armHit_mem v).2
    change a*b≤a at h
    dsimp [a,armHit] at h ⊢
    linarith
  have hX : 0<1-x^2 := sub_pos.2 (pow_lt_one₀ hx.1 hx.2 (by decide))
  have he : 1-armMobius x u*armMobius x v=
      (1-x^2)*(1-a*b)/((1-x*a)*(1-x*b)) := by
    change 1-(a-x)/(1-x*a)*((b-x)/(1-x*b))=_
    change 0<1-x*a at hD
    change 0<1-x*b at hE
    rw [div_mul_div_comm]
    apply (eq_div_iff (mul_pos hD hE).ne').2
    rw [sub_mul,one_mul,div_mul_cancel₀ _ (mul_pos hD hE).ne']
    ring
  unfold realReadLog armMobiusPin
  dsimp only
  rw [he,Real.log_div (mul_pos hX hB).ne' (mul_pos hD hE).ne',
    Real.log_mul hX.ne' hB.ne',Real.log_mul hD.ne' hE.ne']
  change -(Real.log (1-x^2)+Real.log (1-a*b)-(Real.log (1-x*a)+Real.log (1-x*b)))=_
  change _ = -Real.log (1-a*b)+Real.log (1-x*a)+Real.log (1-x*b)-Real.log (1-x^2)
  ring

/-- Mobius recentering exactly preserves the weighted moment distance of
two probability arms. All scalar log terms cancel because their difference
has signed mass zero. -/
theorem armMobius_isometry (P Q : Law) {x : ℝ} (hx : x∈Ico (0:ℝ) 1)
    (hp : ∀ᵐ u ∂P.toMeasure,0<u.val) (hq : ∀ᵐ u ∂Q.toMeasure,0<u.val)
    (hIP : Integrable invValue P.toMeasure) (hIQ : Integrable invValue Q.toMeasure) :
    realReadDist P Q (armMobius x)=realReadDist P Q armHit := by
  let g (u : UnitInterval) := (1-x)*u.val
  have hIC (R : Law) (h : Integrable invValue R.toMeasure) :
      Integrable (fun u=>(g u)⁻¹) R.toMeasure := by
    simp only [g,mul_inv]
    exact h.const_mul _
  have hGood (R : Law) (h : ∀ᵐ u ∂R.toMeasure,0<u.val) :
      ∀ᵐ u ∂R.toMeasure,0<g u ∧ g u≤1-|armMobius x u| := by
    filter_upwards [h] with u hu
    exact ⟨mul_pos (sub_pos.2 hx.2) hu,armMobius_absCost hx u⟩
  have hBase (R : Law) (h : ∀ᵐ u ∂R.toMeasure,0<u.val) :
      ∀ᵐ u ∂R.toMeasure,0<u.val ∧ u.val≤1-|armHit u| := by
    filter_upwards [h] with u hu
    refine ⟨hu,?_⟩
    rw [abs_of_nonneg (armHit_mem u).1]
    unfold armHit
    linarith
  have hS := realRead_dist_quad P Q (armMobius x) (armMobius_meas x)
    (hIC P hIP) (hIC Q hIQ) (hGood P hp) (hGood Q hq)
  have hT := realRead_dist_quad P Q armHit armHit_meas hIP hIQ (hBase P hp) (hBase Q hq)
  have hEq (R S : Law) (hR : ∀ᵐ u ∂R.toMeasure,0<u.val)
      (hI : Integrable invValue R.toMeasure) :
      (∫ u,realReadLog (armMobius x) u ∂independent R S)=
        (∫ u,realReadLog armHit u ∂independent R S)+
        (∫ u,armMobiusPin x u ∂R.toMeasure)+(∫ u,armMobiusPin x u ∂S.toMeasure)-Real.log (1-x^2) := by
    have H := (realRead_log_series R S armHit armHit_meas hI (hBase R hR)
      (Eventually.of_forall fun u=>(abs_of_nonneg (armHit_mem u).1).trans_le (armHit_mem u).2)).1
    have h1 := (armMobiusPin_int R hx).comp_fst S.toMeasure
    have h2 := (armMobiusPin_int S hx).comp_snd R.toMeasure
    have hF : ∀ᵐ u:Input ∂independent R S,0<u.1.val := Measure.quasiMeasurePreserving_fst.ae hR
    calc
      _ = ∫ u:Input,(realReadLog armHit u+armMobiusPin x u.1+armMobiusPin x u.2-Real.log (1-x^2))
              ∂independent R S := integral_congr_ae (hF.mono fun u hu=>armMobius_log hx hu)
      _ = _ := by
        have h3 : Integrable (fun u:Input=>realReadLog armHit u+armMobiusPin x u.1+armMobiusPin x u.2)
            (independent R S) := (H.add h1).add h2
        have h4 : Integrable (fun u:Input=>realReadLog armHit u+armMobiusPin x u.1)
            (independent R S) := H.add h1
        rw [integral_sub h3 (integrable_const _), integral_add h4 h2,integral_add H h1,
          integral_const,probReal_univ,one_smul]
        have ha : (∫ u:Input,armMobiusPin x u.1 ∂independent R S)=∫ r,armMobiusPin x r ∂R.toMeasure := by
          simpa only [independent,mul_one,integral_const,probReal_univ,one_smul] using
            integral_prod_mul (μ:=R.toMeasure) (ν:=S.toMeasure) (armMobiusPin x) (fun _=>(1:ℝ))
        have hb : (∫ u:Input,armMobiusPin x u.2 ∂independent R S)=∫ s,armMobiusPin x s ∂S.toMeasure := by
          simpa only [independent,one_mul,integral_const,probReal_univ,one_smul] using
            integral_prod_mul (μ:=R.toMeasure) (ν:=S.toMeasure) (fun _=>(1:ℝ)) (armMobiusPin x)
        rw [ha,hb]
  unfold realReadDist
  rw [hS.tsum_eq,hT.tsum_eq,hEq P P hp hIP,hEq P Q hp hIP,hEq Q P hq hIQ,hEq Q Q hq hIQ]
  ring

end Response.SATSign

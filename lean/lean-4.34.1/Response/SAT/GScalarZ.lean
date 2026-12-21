module

public import Response.SAT.GIsometry
public import Response.SATModel.Certified
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)
open SATModel.Field (Alive spectrum)
open SATModel.Field.Mobius (view test_near view_meas)

variable {P Q : Law} {a b r D : ℝ}

def atomZ (r D a b : ℝ) := √(r*D)*a*b/(r*a+D*b-r*D*a*b)

def Z (P : Law) (r D : ℝ) := ∫ z, atomZ r D z.1.val z.2.val ∂independent P P

theorem atom_swap (r D a b : ℝ) : atomZ r D a b = atomZ D r b a := by
  unfold atomZ
  rw [mul_comm D r]
  ring

theorem den_left (hr : r ∈ Set.Ioc (0:ℝ) 1) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hD : D ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    r*a ≤ r*a+D*b-r*D*a*b := by
  have h := sub_nonneg.mpr ((mul_le_of_le_one_right hr.1.le ha.2).trans hr.2)
  linarith only [mul_nonneg (mul_nonneg hD.1.le hb.1) h]

theorem atom_le (hr : r ∈ Set.Ioc (0:ℝ) 1) (ha : a ∈ Set.Ioc (0:ℝ) 1)
    (hD : D ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1) :
    |atomZ r D a b| ≤ 1 := by
  have hm := den_left hr (Set.Ioc_subset_Icc_self ha) hD (Set.Ioc_subset_Icc_self hb)
  have hn := den_left hD (Set.Ioc_subset_Icc_self hb) hr (Set.Ioc_subset_Icc_self ha)
  have h₁ := mul_pos hr.1 ha.1
  have h₂ := mul_pos hD.1 hb.1
  have h₃ := mul_pos hr.1 hD.1
  have h₄ := mul_pos ha.1 hb.1
  have h₅ := h₁.trans_le hm
  have h₆ : 0 ≤ √(r*D)*a*b := by rw [mul_assoc]; exact mul_nonneg (sqrt_nonneg _) h₄.le
  rw [atomZ,abs_of_nonneg (div_nonneg h₆ h₅.le),div_le_one h₅]
  apply le_of_sq_le_sq _ h₅.le
  rw [mul_assoc,mul_pow,sq_sqrt h₃.le]
  have h := mul_le_of_le_one_right h₄.le ((mul_le_of_le_one_right ha.1.le hb.2).trans ha.2)
  have hk : D*b ≤ r*a+D*b-r*D*a*b := by linarith only [hn]
  linarith only [mul_le_mul_of_nonneg_left h h₃.le,
    mul_le_mul hm hk h₂.le h₅.le]

theorem Z_int (hr : r ∈ Set.Ioc (0:ℝ) 1) (hD : D ∈ Set.Ioc (0:ℝ) 1)
    (hp : Alive P) (hq : Alive Q) :
    Integrable (fun z => atomZ r D z.1.val z.2.val) (independent P Q) := by
  refine (integrable_const (μ := independent P Q) (1:ℝ)).mono'
    (Measurable.aestronglyMeasurable (by unfold atomZ;fun_prop)) ?_
  have hl : ∀ᵐ p ∂independent P Q, 0 < p.1.val := Measure.quasiMeasurePreserving_fst.ae hp.1
  have hu : ∀ᵐ p ∂independent P Q, 0 < p.2.val := Measure.quasiMeasurePreserving_snd.ae hq.1
  filter_upwards [hl,hu] with p ha hb
  rw [Real.norm_eq_abs]
  exact atom_le hr ⟨ha,p.1.property.2⟩ hD ⟨hb,p.2.property.2⟩

theorem Z_left (hr : r ∈ Set.Ioc (0:ℝ) 1) (hD : D ∈ Set.Ioc (0:ℝ) 1)
    (hb : b ∈ Set.Ioc (0:ℝ) 1) (hp : Alive P) (hq : Alive Q) :
    |(∫ x, atomZ r D x.val b ∂P.toMeasure)-(∫ x, atomZ r D x.val b ∂Q.toMeasure)| ≤
      ‖spectrum P-spectrum Q‖ := by
  let u := D*b
  let v := r*(1-D*b)
  let c := v/(u+v)
  let τ := √(r*D)*b/(u+2*v)
  have hu : 0 < u := mul_pos hD.1 hb.1
  have hv : 0 ≤ v := mul_nonneg hr.1.le
    (sub_nonneg.mpr ((mul_le_of_le_one_right hD.1.le hb.2).trans hD.2))
  have h₁ : 0 < u+v := by positivity
  have h₂ : 0 < u+2*v := by positivity
  have hc : |c| < 1 := by
    rw [abs_of_nonneg (div_nonneg hv h₁.le),div_lt_one h₁]
    linarith
  have ht : 0 ≤ τ := div_nonneg (mul_nonneg (sqrt_nonneg _) hb.1.le) h₂.le
  have ht' : τ ≤ 1 := by
    rw [div_le_one h₂]
    have h₃ : r ≤ u+2*v := by
      have h₄ : 0 ≤ (1-r)*u := mul_nonneg (sub_nonneg.mpr hr.2) hu.le
      unfold u v at *
      linarith only [h₄,hv]
    have h₄ : D*b ≤ u+2*v := by unfold u;linarith only [hv]
    apply le_of_sq_le_sq _ h₂.le
    rw [mul_pow,sq_sqrt (mul_pos hr.1 hD.1).le]
    linarith only [mul_le_mul h₃ h₄ hu.le h₂.le,
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hb.1.le hb.2) (mul_pos hr.1 hD.1).le]
  have he (x : UnitInterval) : atomZ r D x.val b = τ*(1 + view c x) := by
    have hd : 0 < u+v*x.val := by have := x.property.1; positivity
    have hw : r*x.val+D*b-r*D*x.val*b = u+v*x.val := by unfold u v;ring
    unfold atomZ τ view SATModel.Field.Mobius.flip c
    rw [hw, show 1 - v/(u+v)*(1-x.val) = (u+v*x.val)/(u+v) by
      rw [div_mul_eq_mul_div,sub_div' h₁.ne']; congr 1;ring]
    rw [div_div_eq_mul_div,div_sub' h₁.ne',div_mul_cancel₀ _ h₁.ne',
      one_add_div hd.ne',←mul_div_assoc]
    congr 1
    rw [div_mul_eq_mul_div,eq_div_iff h₂.ne']
    ring
  have hi {U : Law} (ha : Alive U) : Integrable (view c) U.toMeasure := by
    simpa [SATModel.Field.Mobius.test] using SATModel.Field.Mobius.joint_int hc
      (by norm_num : |(0:ℝ)|+|1| ≤ 1) ha 1 0
  have hx := SATModel.Field.Mobius.powers hc hp hq 1
  simp only [pow_one,Nat.cast_one,one_mul] at hx
  simp_rw [he, integral_const_mul, integral_add (integrable_const _) (hi hp),
    integral_add (integrable_const _) (hi hq), integral_const,probReal_univ,one_smul]
  rw [←mul_sub,add_sub_add_left_eq_sub,abs_mul,abs_of_nonneg ht]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans hx

theorem Z_right (hr : r ∈ Set.Ioc (0:ℝ) 1) (hD : D ∈ Set.Ioc (0:ℝ) 1)
    (ha : a ∈ Set.Ioc (0:ℝ) 1) (hp : Alive P) (hq : Alive Q) :
    |(∫ x, atomZ r D a x.val ∂P.toMeasure)-(∫ x, atomZ r D a x.val ∂Q.toMeasure)| ≤
      ‖spectrum P-spectrum Q‖ := by
  simp_rw [atom_swap r D a]
  exact Z_left hD hr ha hp hq

theorem Z_near (hr : r ∈ Set.Ioc (0:ℝ) 1) (hD : D ∈ Set.Ioc (0:ℝ) 1)
    (hp : Alive P) (hq : Alive Q) :
    |Z P r D-Z Q r D| ≤ 2*‖spectrum P-spectrum Q‖ := by
  let f := fun z : Input => atomZ r D z.1.val z.2.val
  have hi := Z_int hr hD hp hp
  have hj := Z_int hr hD hq hp
  have hk := Z_int hr hD hq hq
  apply (abs_sub_le (Z P r D) (∫ z, f z ∂independent Q P) (Z Q r D)).trans
  unfold Z independent at *
  rw [two_mul]
  apply add_le_add
  · rw [integral_prod_symm f hi,integral_prod_symm f hj,
      ←integral_sub hi.integral_prod_right hj.integral_prod_right,←Real.norm_eq_abs]
    simpa only [f,probReal_univ,mul_one] using!
      norm_integral_le_of_norm_le_const (hp.1.mono fun b hb =>
        (Real.norm_eq_abs _).le.trans (Z_left hr hD ⟨hb,b.property.2⟩ hp hq))
  rw [integral_prod f hj,integral_prod f hk,
    ←integral_sub hj.integral_prod_left hk.integral_prod_left,←Real.norm_eq_abs]
  simpa only [f,probReal_univ,mul_one] using!
    norm_integral_le_of_norm_le_const (hq.1.mono fun a ha =>
      (Real.norm_eq_abs _).le.trans (Z_right hr hD ⟨ha,a.property.2⟩ hp hq))

open SATModel.Field (Box Rates arm_warning)
open SATModel.Field.Mesh (verified_accurate surrogate uniform_arm)

theorem Z_proxy {d : ℝ} (hr : r ∈ Set.Ioc (0:ℝ) 1) (hD : D ∈ Set.Ioc (0:ℝ) 1)
    (hd : d ∈ Rates) (hp : P ∈ Box) (hq : Alive Q)
    (hs : ‖spectrum surrogate-spectrum Q‖ ≤ 0.000008) :
    |Z (armPrior d P) r D-Z Q r D| ≤ 0.0000302 := by
  obtain ⟨ha,_,hu⟩ := uniform_arm verified_accurate hd hp
  rw [arm_warning] at ha hu
  refine (Z_near hr hD ha hq).trans ?_
  have hh := norm_sub_le_norm_sub_add_norm_sub (spectrum (armPrior d P))
    (spectrum surrogate) (spectrum Q)
  linarith only [hh,hu,hs]

end Response.SAT.Frame
#print axioms Response.SAT.Frame.Z_left
#print axioms Response.SAT.Frame.Z_near
#print axioms Response.SAT.Frame.Z_proxy

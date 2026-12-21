module

public import Response.SAT.GInterp
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)
open SATModel.Field (Alive)
variable {x y z p q p' q' L t A B r D a b : ℝ} {P : Law}

theorem hit_mem (ha : A ∈ Set.Ioc (0:ℝ) 1) (hb : B ∈ Set.Ioc (0:ℝ) 1) :
    hitZ A B ∈ Set.Ico (0:ℝ) 1 ∧ hitZ B A ∈ Set.Ico (0:ℝ) 1 ∧ hitZ A B+hitZ B A ≤ 1 := by
  have h : (1:ℝ) ∈ Set.Ioc (0:ℝ) 1 := by norm_num
  have hs := side_bounds ha hb h
  obtain ⟨hl,hr⟩ := side_eq ha hb h
  rwa [hl,hr,one_mul] at hs

private theorem gain (hx : x ∈ Set.Ico (0:ℝ) 1) (hy : y ∈ Set.Ico (0:ℝ) 1)
    (hl : 1 ≤ L) (he : 1-y = L*(1-x)) :
    0.7393476*(L-1) ≤ L*five y-five x := by
  have hm (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) :
      (L-1)*(1-t) ≤ L*lens t y-lens t x := by
    have hx' := sub_pos.mpr ((mul_le_of_le_one_right ht.1 hx.2.le).trans_lt ht.2)
    have hy' := sub_pos.mpr ((mul_le_of_le_one_right ht.1 hy.2.le).trans_lt ht.2)
    have hr : L*lens t y-lens t x = (L-1)*(1-t)/((1-t*y)*(1-t*x)) := by
      unfold lens
      field_simp
      linear_combination -t*he
    rw [hr,le_div_iff₀ (mul_pos hy' hx')]
    exact mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ht.2.le))
      ((mul_le_of_le_one_right hy'.le (sub_le_self _ (mul_nonneg ht.1 hx.1))).trans
        (sub_le_self _ (mul_nonneg ht.1 hy.1)))
  have h := blend_order hm
  unfold five blend
  unfold blend at h
  linarith only [h]

private theorem bump_left (_hx : 0 ≤ x) (hy : x ≤ y) (hz : 0 ≤ z) (hs : y+z ≤ 1) :
    bump x z ≤ bump y z := by
  have hd (a b : ℝ) (ha : a ≤ 1) (hb : b ≤ 1) :
      lens 0.27 a-lens 0.27 b = 0.27*(a-b)/((1-0.27*a)*(1-0.27*b)) := by
    have h₁ : 0 < 1-0.27*a := by linarith
    have h₂ : 0 < 1-0.27*b := by linarith
    unfold lens
    field_simp
    ring
  have hw : lens 0.27 y-lens 0.27 x ≤ lens 0.27 (y+z)-lens 0.27 (x+z) := by
    rw [hd y x (by linarith) (by linarith),hd _ _ hs (by linarith),add_sub_add_right_eq_sub]
    apply div_le_div_of_nonneg_left (by linarith)
      (mul_pos (by linarith) (by linarith))
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  unfold bump
  linarith only [hw]

theorem fee_le (hp : p ∈ Set.Ico (0:ℝ) 1) (hq : q ∈ Set.Ico (0:ℝ) 1)
    (hs : p+q ≤ 1) (hp' : p' ∈ Set.Ico (0:ℝ) 1) (hq' : q' ∈ Set.Ico (0:ℝ) 1)
    (hl : 1 ≤ L) (hu : 1-p' = L*(1-p)) (hv : 1-q' = L*(1-q)) (i : Bool) :
    ceilingFee i p q ≤ L*ceilingFee i p' q' := by
  have hp₁ : p' ≤ p := by linarith only [hu,mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hp.2.le)]
  have hq₁ : q' ≤ q := by linarith only [hv,mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hq.2.le)]
  have hs₁ := bump_left hp'.1 hp₁ hq'.1 (by linarith only [hs,hq₁])
  have hs₂ := bump_left hq'.1 hq₁ hp.1 (by linarith only [hs])
  have hs₃ : bump p' q' ≤ bump p q := by
    unfold bump at hs₁ hs₂ ⊢
    rw [add_comm q' p,add_comm q p] at hs₂
    linarith only [hs₁,hs₂]
  have hβ : 0 ≤ β := by unfold β;norm_num
  have hm : β*bump p q ≤ 0.2606524 := by
    have hk := mul_le_of_le_one_right (mul_nonneg (show (0:ℝ) ≤ 0.2606524 by norm_num) hp.1) hq.2.le
    exact (bump_le hp.1 hq.1 hs).trans (hk.trans (mul_le_of_le_one_right (by norm_num) hp.2.le))
  have hr := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs₃ hβ) (show 0 ≤ L by linarith)
  have ht := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hl)
  cases i <;> simp only [ceilingFee,ite_true,ite_false,Bool.false_eq_true] <;>
    linarith only [hr,ht,hl,gain hp hp' hl hu,gain hq hq' hl hv]

theorem scale_hit (ha : A ∈ Set.Ioc (0:ℝ) 1) (hb : B ∈ Set.Ioc (0:ℝ) 1)
    (ht : 1 ≤ t) (hta : t*A ∈ Set.Ioc (0:ℝ) 1) (htb : t*B ∈ Set.Ioc (0:ℝ) 1) (i : Bool) :
    ceilingFee i (hitZ B A) (hitZ A B) ≤
      t*massZ A B/massZ (t*A) (t*B)*ceilingFee i (hitZ (t*B) (t*A)) (hitZ (t*A) (t*B)) := by
  have hm := mass_pos ha hb
  have hn := mass_pos hta htb
  have hu := hit_mem hb ha
  have hv := hit_mem htb hta
  apply fee_le hu.1 hu.2.1 hu.2.2 hv.1 hv.2.1
  · rw [le_div_iff₀ hn]
    unfold massZ
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr ht)
      (show 0 ≤ t by linarith only [ht])) (mul_pos ha.1 hb.1).le]
  · unfold hitZ
    rw [show massZ (t*B) (t*A) = massZ (t*A) (t*B) by unfold massZ;ring,
      show massZ B A = massZ A B by unfold massZ;ring]
    field_simp
    unfold massZ
    ring
  · unfold hitZ
    field_simp
    unfold massZ
    ring

theorem radial_atom (hr : r ∈ Set.Ioc (0:ℝ) 1) (hD : D ∈ Set.Ioc (0:ℝ) 1)
    (ht : 1 ≤ t) (htr : t*r ∈ Set.Ioc (0:ℝ) 1) (htD : t*D ∈ Set.Ioc (0:ℝ) 1)
    (i : Bool) (z : Input) (ha : 0 < z.1.val) (hb : 0 < z.2.val) :
    mixZ i (deskZ r D z) ≤ mixZ i (deskZ (t*r) (t*D) z) := by
  have hu : z.1.val ∈ Set.Ioc (0:ℝ) 1 := ⟨ha,z.1.property.2⟩
  have hv : z.2.val ∈ Set.Ioc (0:ℝ) 1 := ⟨hb,z.2.property.2⟩
  have h₁ := prod_pos hr hu
  have h₂ := prod_pos hD hv
  have h₃ := prod_pos htr hu
  have h₄ := prod_pos htD hv
  rw [mul_assoc] at h₃ h₄
  have h := scale_hit h₁ h₂ ht h₃ h₄ i
  have hm := mass_pos h₁ h₂
  have hn := mass_pos h₃ h₄
  have ht' : 0 ≤ t := by linarith only [ht]
  unfold deskZ
  rw [←mix_at h₁ h₂,mul_assoc t r,mul_assoc t D,←mix_at h₃ h₄,
    show t*r*(t*D) = t^2*(r*D) by ring,sqrt_mul (sq_nonneg _),sqrt_sq ht']
  apply le_trans (mul_le_mul_of_nonneg_left h (by positivity))
  exact le_of_eq (by field_simp)

theorem price_radial (hp : Alive P) (hr : r ∈ Set.Ioc (0:ℝ) 1) (hD : D ∈ Set.Ioc (0:ℝ) 1)
    (ht : 1 ≤ t) (htr : t*r ∈ Set.Ioc (0:ℝ) 1) (htD : t*D ∈ Set.Ioc (0:ℝ) 1) (i : Bool) :
    priceZ P i r D ≤ priceZ P i (t*r) (t*D) := by
  obtain ⟨hi,he⟩ := mix_bill hp hr hD i
  obtain ⟨hj,hf⟩ := mix_bill hp htr htD i
  rw [priceZ,priceZ,←he,←hf]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine integral_mono_ae hi hj ?_
  have ha : ∀ᵐ p ∂independent P P, 0 < p.1.val := Measure.quasiMeasurePreserving_fst.ae hp.1
  have hb : ∀ᵐ p ∂independent P P, 0 < p.2.val := Measure.quasiMeasurePreserving_snd.ae hp.1
  filter_upwards [ha,hb] with z a b
  exact radial_atom hr hD ht htr htD i z a b

theorem price_ceiling (hp : Alive P) (hr : r ∈ Set.Ioc (0:ℝ) 1)
    (hD : D ∈ Set.Ioc (0:ℝ) 1) (i : Bool) :
    priceZ P i r D ≤ 12.80036*(1.97*Z P r D) := by
  obtain ⟨hi,he⟩ := mix_bill hp hr hD i
  rw [priceZ,←he,Z]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [←integral_const_mul]
  refine integral_mono_ae hi ((Z_int hr hD hp hp).const_mul _) ?_
  have ha : ∀ᵐ p ∂independent P P, 0 < p.1.val := Measure.quasiMeasurePreserving_fst.ae hp.1
  have hb : ∀ᵐ p ∂independent P P, 0 < p.2.val := Measure.quasiMeasurePreserving_snd.ae hp.1
  filter_upwards [ha,hb] with z a b
  have hu : z.1.val ∈ Set.Ioc (0:ℝ) 1 := ⟨a,z.1.property.2⟩
  have hv : z.2.val ∈ Set.Ioc (0:ℝ) 1 := ⟨b,z.2.property.2⟩
  have hh := hit_mem (prod_pos hD hv) (prod_pos hr hu)
  have hm := (ceiling_bound hh.1 hh.2.1 hh.2.2 i).2
  unfold deskZ
  rw [←scaled_mix i hr hD hu hv,mul_comm (1.97:ℝ)]
  refine mul_le_mul_of_nonneg_left hm ?_
  have ht := (mul_pos hr.1 a).trans_le (den_left hr z.1.property hD z.2.property)
  unfold atomZ
  positivity

end Response.SAT.Frame
#print axioms Response.SAT.Frame.price_radial
#print axioms Response.SAT.Frame.price_ceiling

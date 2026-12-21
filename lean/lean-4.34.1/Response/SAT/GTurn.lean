module

public import Response.SAT.GIsometry
public import Response.SAT.GWeight
public import Response.SATModel.UniformArm
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Disk.Geo
open ER (Law UnitInterval)
open SATModel.Field (spectrum Alive)
open SATModel.Field.Mobius (test_near)
variable {P Q : Law} {a b t : ℝ}

theorem left_formula (hb : b ∈ Set.Ioc (0:ℝ) 1) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (i : ℕ) (x : UnitInterval) :
    row i t x.val b =
      let c := 1-t*b
      b/c * SATModel.Field.Mobius.test (c/(1+c)) (c/(1+c)) c x ^ (i+1) := by
  have htb := mul_pos ht.1 hb.1
  have hc := sub_pos.mpr ((mul_le_of_le_one_right ht.1.le hb.2).trans_lt ht.2)
  have hv : 0 < x.val+(1-x.val)*t*b := by
    nlinarith only [x.property.1,htb,hc,mul_nonneg x.property.1 hc.le]
  have hw : 0 < 1-(1-t*b)*(1-x.val) := by linarith only [hv]
  have hh : 0 < 1+(1-t*b) := by linarith
  let c := 1-t*b
  have he : SATModel.Field.Mobius.test (c/(1+c)) (c/(1+c)) c x =
      x.val*c/(x.val+(1-x.val)*t*b) := by
    unfold SATModel.Field.Mobius.test SATModel.Field.Mobius.view SATModel.Field.Mobius.flip c
    rw [eq_div_iff hv.ne']
    field_simp [hw.ne',hh.ne']
    ring
  change _ = b/c * SATModel.Field.Mobius.test (c/(1+c)) (c/(1+c)) c x ^ (i+1)
  rw [he,pow_succ]
  unfold row c
  rw [mul_comm (_^i), ← mul_assoc]
  congr 1
  rw [← mul_div_assoc,div_mul_eq_mul_div,mul_comm x.val (1-t*b),← mul_assoc,
    mul_right_comm b (1-t*b),mul_div_cancel_right₀ _ hc.ne',mul_comm b]

theorem right_formula (ha : a ∈ Set.Ioc (0:ℝ) 1) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (i : ℕ) (x : UnitInterval) :
    row i t a x.val =
      let c := (1-a)*t/(a+(1-a)*t)
      let τ := t/(a+2*(1-a)*t)
      let y := SATModel.Field.Mobius.test (1-τ) (-τ) c x
      a/t*(y^i-y^(i+1)) := by
  have ha' := ha.1
  have ht' := ht.1
  have hh := sub_nonneg.mpr ha.2
  have h₁ : 0 < a+(1-a)*t := by positivity
  have h₂ : 0 < a+2*(1-a)*t := by positivity
  have h₃ : 0 < a+(1-a)*t*x.val := by have := x.property.1; positivity
  let c := (1-a)*t/(a+(1-a)*t)
  let τ := t/(a+2*(1-a)*t)
  have he : SATModel.Field.Mobius.test (1-τ) (-τ) c x =
      a*(1-t*x.val)/(a+(1-a)*t*x.val) := by
    unfold SATModel.Field.Mobius.test SATModel.Field.Mobius.view SATModel.Field.Mobius.flip c τ
    rw [show 1 - (1-a)*t/(a+(1-a)*t)*(1-x.val) =
      (a+(1-a)*t*x.val)/(a+(1-a)*t) by
        rw [div_mul_eq_mul_div,sub_div' h₁.ne']; congr 1;ring]
    rw [div_div_eq_mul_div]
    rw [←mul_div_assoc, neg_mul,neg_div,←sub_eq_add_neg,sub_div' h₃.ne']
    congr 1
    field_simp [h₁.ne',h₂.ne']
    ring
  dsimp only
  rw [he,pow_succ,← mul_one_sub, mul_comm (_^i),← mul_assoc]
  unfold row
  congr 1
  rw [sub_div' h₃.ne', ←mul_div_assoc, div_mul_eq_mul_div]
  congr 1
  rw [eq_div_iff ht'.ne']
  ring

theorem left_error (hp : Alive P) (hq : Alive Q)
    (hb : b ∈ Set.Ioc (0:ℝ) 1) (ht : t ∈ Set.Ioo (0:ℝ) 1) (i : ℕ) :
    |(∫ x, row i t x.val b ∂P.toMeasure) - (∫ x, row i t x.val b ∂Q.toMeasure)| ≤
      (i+1)*‖spectrum P-spectrum Q‖ := by
  let c := 1-t*b
  have hc : 0 < c := sub_pos.mpr ((mul_le_of_le_one_right ht.1.le hb.2).trans_lt ht.2)
  have hc' : |c| < 1 := by rw [abs_of_pos hc]; exact sub_lt_self _ (mul_pos ht.1 hb.1)
  have hd : 0 < 1+c := by positivity
  have hv : |c/(1+c)|+|c/(1+c)| ≤ 1 := by
    rw [abs_of_pos (div_pos hc hd), ← add_div, div_le_iff₀ hd]
    linarith only [(le_abs_self c).trans hc'.le]
  have hx := test_near hc' hv hp hq (i+1)
  simp_rw [left_formula hb ht i, integral_const_mul]
  rw [← mul_sub,abs_mul,abs_of_pos (div_pos hb.1 hc)]
  apply (mul_le_mul_of_nonneg_left hx (div_pos hb.1 hc).le).trans
  rw [abs_of_pos (div_pos hc hd), Nat.cast_succ, ←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [mul_left_comm,div_mul_div_comm, mul_comm c (1+c), mul_div_mul_right _ _ hc.ne']
  exact mul_le_of_le_one_right (by positivity) ((div_le_one hd).mpr (by linarith [hb.2]))

theorem right_error (hp : Alive P) (hq : Alive Q)
    (ha : a ∈ Set.Ioc (0:ℝ) 1) (ht : t ∈ Set.Ioo (0:ℝ) 1) (i : ℕ) :
    |(∫ x, row i t a x.val ∂P.toMeasure) - (∫ x, row i t a x.val ∂Q.toMeasure)| ≤
      (2*i+1)*‖spectrum P-spectrum Q‖ := by
  let c := (1-a)*t/(a+(1-a)*t)
  let τ := t/(a+2*(1-a)*t)
  have ha' := ha.1
  have ht' := ht.1
  have hh := sub_nonneg.mpr ha.2
  have h₁ : 0 < a+(1-a)*t := by positivity
  have h₂ : 0 < a+2*(1-a)*t := by positivity
  have hc : |c| < 1 := by
    unfold c
    rw [abs_of_nonneg (by positivity),div_lt_one h₁]
    linarith
  have hp' : 0 < τ := div_pos ht' h₂
  have hτ : 0 ≤ 1-τ := by
    refine sub_nonneg.mpr ((div_le_one h₂).mpr ?_)
    linarith only [mul_nonneg hh ht'.le,mul_nonneg ha'.le (sub_nonneg.mpr ht.2.le)]
  have hv : |1-τ| + |-τ| ≤ 1 := by rw [abs_neg,abs_of_pos hp',abs_of_nonneg hτ];linarith
  have hi {U : Law} (hu : Alive U) (n : ℕ) :
      Integrable (fun x => SATModel.Field.Mobius.test (1-τ) (-τ) c x ^ n) U.toMeasure := by
    simpa using SATModel.Field.Mobius.joint_int hc hv hu n 0
  have he (U : Law) (hu : Alive U) :
      (∫ x, row i t a x.val ∂U.toMeasure) =
      a/t*((∫ x, SATModel.Field.Mobius.test (1-τ) (-τ) c x ^ i ∂U.toMeasure) -
        (∫ x, SATModel.Field.Mobius.test (1-τ) (-τ) c x ^ (i+1) ∂U.toMeasure)) := by
    rw [← integral_sub (hi hu i) (hi hu (i+1)),← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall (right_formula ha ht i))
  rw [he P hp,he Q hq,← mul_sub,abs_mul,abs_of_pos (div_pos ha' ht'),sub_sub_sub_comm]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) (div_pos ha' ht').le).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add (test_near hc hv hp hq i)
    (test_near hc hv hp hq (i+1))) (div_pos ha' ht').le).trans
  rw [abs_neg,abs_of_pos hp',Nat.cast_succ]
  have hz : a/t*τ ≤ 1 := by
    rw [show a/t*τ = a/(a+2*(1-a)*t) by unfold τ;field_simp,div_le_one h₂]
    exact le_add_of_nonneg_right (by positivity)
  have hw := mul_le_mul_of_nonneg_right hz
    (show 0 ≤ (2*i+1:ℝ)*‖spectrum P - spectrum Q‖ by positivity)
  linarith only [hw]

theorem row_cross (hp : Alive P) (hq : Alive Q) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (i : ℕ) : Integrable (fun p : Input => row i t p.1.val p.2.val)
      (independent P Q) := by
  have hl : ∀ᵐ p ∂independent P Q, 0 < p.1.val := Measure.quasiMeasurePreserving_fst.ae hp.1
  refine ((test_int (i := i) ht hp.1 hq.1).re).congr ?_
  filter_upwards [hl] with p ha
  change (pole i t p.1.val p.2.val).re = _
  have he : pole i t p.1.val p.2.val = (row i t p.1.val p.2.val:ℂ) := by
    unfold pole den row
    split
    · rename_i h
      simp [h,mul_div_cancel_left₀ _ ha.ne',ha.ne']
    push_cast
    rfl
  rw [he,Complex.ofReal_re]

theorem zero_mean (hp : Alive P) (i : ℕ) :
    mean i 0 P = SATModel.moment P 1 := by
  have hl : ∀ᵐ p ∂independent P P, 0 < p.1.val := Measure.quasiMeasurePreserving_fst.ae hp.1
  have he : mean i 0 P = ∫ p, p.2.val ∂independent P P := by
    unfold mean
    refine integral_congr_ae ?_
    filter_upwards [hl] with p ha
    simp [row,mul_div_cancel_left₀ _ ha.ne',ha.ne']
  rw [he,independent,integral_fun_snd (fun x : UnitInterval => x.val),probReal_univ,one_smul]
  simp [SATModel.moment]

theorem mean_near (hp : Alive P) (hq : Alive Q) (ht : t ∈ Set.Ico (0:ℝ) 1) (i : ℕ) :
    |mean i t P - mean i t Q| ≤ (3*i+2)*‖spectrum P-spectrum Q‖ := by
  rcases ht.1.eq_or_lt with he|he
  · subst t
    have hh := lp.norm_apply_le_norm (by norm_num) (spectrum P - spectrum Q) 0
    rw [Real.norm_eq_abs] at hh
    rw [zero_mean hp,zero_mean hq,(SATModel.Field.spectrum_head hp).1,
      (SATModel.Field.spectrum_head hq).1,sub_sub_sub_cancel_left,abs_sub_comm,
      ←SATModel.Field.coord_sub,SATModel.Field.coord]
    simp only [Nat.cast_zero,zero_add,sqrt_one,mul_one]
    exact hh.trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) i]))
  have hu : t ∈ Set.Icc (0:ℝ) 1 := ⟨he.le,ht.2.le⟩
  let f := fun z : Input => row i t z.1.val z.2.val
  have hi := row_cross hp hp hu i
  have hj := row_cross hq hp hu i
  have hk := row_cross hq hq hu i
  have hh := abs_sub_le (mean i t P) (∫ z, f z ∂independent Q P) (mean i t Q)
  apply hh.trans
  rw [show (3*i+2:ℝ)*‖spectrum P-spectrum Q‖ =
    (i+1)*‖spectrum P-spectrum Q‖+(2*i+1)*‖spectrum P-spectrum Q‖ by ring]
  unfold mean independent at *
  apply add_le_add
  · rw [integral_prod_symm f hi,integral_prod_symm f hj,
      ←integral_sub hi.integral_prod_right hj.integral_prod_right,←Real.norm_eq_abs]
    simpa only [f,probReal_univ,mul_one] using!
      norm_integral_le_of_norm_le_const (hp.1.mono fun b hb =>
        (Real.norm_eq_abs _).le.trans (left_error hp hq ⟨hb,b.property.2⟩ ⟨he,ht.2⟩ i))
  rw [integral_prod f hj,integral_prod f hk,
    ←integral_sub hj.integral_prod_left hk.integral_prod_left,←Real.norm_eq_abs]
  simpa only [f,probReal_univ,mul_one] using!
    norm_integral_le_of_norm_le_const (hq.1.mono fun a ha =>
      (Real.norm_eq_abs _).le.trans (right_error hp hq ⟨ha,a.property.2⟩ ⟨he,ht.2⟩ i))

theorem image_near (hp : Alive P) (hq : Alive Q) (i : ℕ) :
    image P i ≤ image Q i + (3*i+2)*‖spectrum P-spectrum Q‖ := by
  have hz : ∀ z ∈ probes, z.1 < 100 := by unfold probes; simp
  have h : image P i ≤ avg probes 10000
      (fun z => mean i (pt 100 z) Q + (3*i+2)*‖spectrum P-spectrum Q‖) := by
    refine avg_mono fun z h => ?_
    have ht : pt 100 z ∈ Set.Ico (0:ℝ) 1 := by
      refine ⟨(pt_mem h).1,?_⟩
      unfold pt
      exact (div_lt_one (by norm_num : (0:ℝ)<↑(100:ℕ))).mpr (by exact_mod_cast hz z h)
    linarith only [(abs_le.mp (mean_near hp hq ht i)).2]
  rw [shift,probes_ok.1] at h
  norm_num only [Nat.cast_ofNat,div_self (by norm_num : (10000:ℝ) ≠ 0),one_mul] at h
  exact h

end Response.SAT.Disk.Geo

#print axioms Response.SAT.Disk.Geo.left_error
#print axioms Response.SAT.Disk.Geo.right_error
#print axioms Response.SAT.Disk.Geo.mean_near
#print axioms Response.SAT.Disk.Geo.image_near

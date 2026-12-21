module

public import Response.SAT.GCell
public import Response.SAT.GZMass
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Frame
open ER (Law UnitInterval)
open SATModel.Field (Box Rates Alive arm_warning)
open SATModel.Field.Mesh (uniform_arm verified_accurate)

namespace Cell
variable {u v D k w d : ℝ} {P : Law}

theorem atom (h : Cell u v D) (hk : k ∈ Set.Ioc (0:ℝ) 1) (hw : w ∈ Set.Ioc (0:ℝ) 1)
    {a b : ℝ} (ha : a ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1) :
    |atomZ (k*D) w a b -
      (left u v D * atomZ (k*u^2) w a b + right u v D * atomZ (k*v^2) w a b)| ≤
      0.00013203125 * atomZ (k*D) w a b := by
  let c := √(k*w)*a*b
  let A := w*b
  let B := k*a*(1-w*b)
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (sqrt_nonneg _) ha.1.le) hb.1.le
  have hA : 0 < A := mul_pos hw.1 hb.1
  have hB : 0 ≤ B := mul_nonneg (mul_pos hk.1 ha.1).le
    (sub_nonneg.mpr ((mul_le_of_le_one_right hw.1.le hb.2).trans hw.2))
  have he : ∀ z : ℝ, atomZ (k*z) w a b = c*(√z/(A+B*z)) := by
    intro z
    unfold atomZ c A B
    rw [mul_right_comm k z w,sqrt_mul (mul_pos hk.1 hw.1).le,
      show k*z*a+w*b-k*w*z*a*b = w*b+k*a*(1-w*b)*z by ring]
    ring
  rw [he,he,he,sqrt_sq h.upos.le,sqrt_sq h.pos.le,mul_left_comm (left u v D) c,
    mul_left_comm (right u v D) c,←mul_add,←mul_sub,abs_mul,abs_of_nonneg hc,mul_left_comm _ c]
  exact mul_le_mul_of_nonneg_left (h.fraction hA hB) hc

theorem core (h : Cell u v D) (hv : v ≤ 1)
    (hp : Alive P) (hk : k ∈ Set.Ioc (0:ℝ) 1) (hw : w ∈ Set.Ioc (0:ℝ) 1) :
    |Z P (k*D) w-(left u v D * Z P (k*u^2) w+right u v D * Z P (k*v^2) w)| ≤
      0.00013203125 * Z P (k*D) w := by
  let W := fun z : ℝ => fun p : Input => atomZ (k*z) w p.1.val p.2.val
  have hm : v^2 ≤ 1 := by nlinarith only [h.pos,hv]
  have hi : Integrable (W D) (independent P P) :=
    Z_int (prod_pos hk ⟨h.dpos,h.hi.trans hm⟩) hw hp hp
  have hj : Integrable (W (u^2)) (independent P P) :=
    Z_int (prod_pos hk ⟨sq_pos_of_pos h.upos,h.sq_lt.le.trans hm⟩) hw hp hp
  have hl : Integrable (W (v^2)) (independent P P) :=
    Z_int (prod_pos hk ⟨sq_pos_of_pos h.pos,hm⟩) hw hp hp
  have hx := hj.const_mul (left u v D)
  have hy := hl.const_mul (right u v D)
  have hxy : Integrable (fun p => left u v D * W (u^2) p + right u v D * W (v^2) p)
      (independent P P) := hx.add hy
  change |(∫ p,W D p ∂independent P P)-(left u v D * (∫ p,W (u^2) p ∂independent P P)
    +right u v D*(∫ p,W (v^2) p ∂independent P P))| ≤
    0.00013203125*(∫ p,W D p ∂independent P P)
  rw [←integral_const_mul,←integral_const_mul,←integral_const_mul,←integral_add hx hy,
    ←integral_sub hi hxy]
  refine (abs_integral_le_integral_abs).trans
    (integral_mono_ae (hi.sub hxy).abs (hi.const_mul _) ?_)
  have ha : ∀ᵐ p ∂independent P P, 0 < p.1.val := Measure.quasiMeasurePreserving_fst.ae hp.1
  have hb : ∀ᵐ p ∂independent P P, 0 < p.2.val := Measure.quasiMeasurePreserving_snd.ae hp.1
  filter_upwards [ha,hb] with z a b
  exact h.atom hk hw ⟨a,z.1.property.2⟩ ⟨b,z.2.property.2⟩

theorem Z_bound (h : Cell u v D) (hv : v ≤ 1)
    (hd : d ∈ Rates) (hp : P ∈ Box) (he : SAT.scalar d P = P)
    (hk : k ∈ Set.Ioc (0:ℝ) 1) (hw : w ∈ Set.Ioc (0:ℝ) 1) :
    |Z (armPrior d P) (k*D) w - (left u v D * Z (armPrior d P) (k*u^2) w +
      right u v D * Z (armPrior d P) (k*v^2) w)| ≤ 0.0000187484375 := by
  obtain ⟨ha,_,_⟩ := uniform_arm verified_accurate hd hp
  rw [arm_warning] at ha
  have hm : v^2 ≤ 1 := by nlinarith only [h.pos,hv]
  have hi := Z_le hd hp he (prod_pos hk ⟨h.dpos,h.hi.trans hm⟩) hw
  exact (h.core hv ha hk hw).trans (by linarith only [hi])

theorem cost_left (h : Cell u v D) (hv : v ≤ 1)
    (hd : d ∈ Rates) (hp : P ∈ Box) (he : SAT.scalar d P = P)
    (hw : w ∈ Set.Ioc (0:ℝ) 1) (i : Bool) :
    |priceZ (armPrior d P) i D w -
      (left u v D * priceZ (armPrior d P) i (u^2) w +
        right u v D * priceZ (armPrior d P) i (v^2) w)| ≤ budgetZ i * 0.0000187484375 := by
  refine interp_Z (by norm_num) i ?_
  intro c hc e he'
  exact h.Z_bound hv hd hp he hc (prod_pos he' hw)

theorem cost_right (h : Cell u v D) (hv : v ≤ 1)
    (hd : d ∈ Rates) (hp : P ∈ Box) (he : SAT.scalar d P = P)
    (hw : w ∈ Set.Ioc (0:ℝ) 1) (hk : k ∈ Set.Ioc (0:ℝ) 1) (i : Bool) :
    |priceZ (armPrior d P) i w (k*D) -
      (left u v D * priceZ (armPrior d P) i w (k*u^2) +
        right u v D * priceZ (armPrior d P) i w (k*v^2))| ≤ budgetZ i * 0.0000187484375 := by
  refine interp_Z (by norm_num) i ?_
  intro c hc e he'
  rw [←mul_assoc e,←mul_assoc e,←mul_assoc e,
    Z_swap _ (c*w),Z_swap _ (c*w),Z_swap _ (c*w)]
  exact h.Z_bound hv hd hp he (prod_pos he' hk) (prod_pos hc hw)

end Cell
end Response.SAT.Frame
#print axioms Response.SAT.Frame.Cell.cost_left
#print axioms Response.SAT.Frame.Cell.cost_right

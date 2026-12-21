module

public import SATNullInsertDerivative
public import Response.SAT.Node
@[expose] public section

/-! Identify the insertion maps with the selected star's existing scalar readout. -/

noncomputable section
namespace Response.SATSign
open Response.ER (UnitInterval)
open Response.SAT

def nullInsertSurvival (a p : UnitInterval) : UnitInterval :=
  ⟨a.val*(1-p.val), mul_nonneg a.property.1 (sub_nonneg.mpr p.property.2),
    (mul_le_of_le_one_right a.property.1 (sub_le_self _ p.property.1)).trans a.property.2⟩

theorem nullInsertAlive_factor (a b p : UnitInterval) (h : W a.val b.val≠0) :
    (alive (nullInsertSurvival a p) b).val =
      (alive a b).val*nullInsertDen (report b a).val p.val := by
  change W (a.val*(1-p.val)) b.val = W a.val b.val*(1-p.val*update b.val a.val)
  unfold update force
  have hs : W b.val a.val=W a.val b.val := by unfold W; ring
  rw [hs]
  field_simp [h]
  unfold W
  ring

theorem nullInsertAlive_ratio (a b p x : UnitInterval) (h : W a.val b.val≠0) :
    (alive (nullInsertSurvival a p) b).val/(alive (nullInsertSurvival a x) b).val =
      nullInsertDen (report b a).val p.val/nullInsertDen (report b a).val x.val := by
  rw [nullInsertAlive_factor a b p h, nullInsertAlive_factor a b x h]
  exact mul_div_mul_left _ _ h

private theorem nullInsertDen_pos (v p : UnitInterval) (hp : p.val<1) :
    0<nullInsertDen v.val p.val :=
  sub_pos.mpr ((mul_le_of_le_one_right p.property.1 v.property.2).trans_lt hp)

/-- Inserting a warning into the first arm produces the aligned Möbius
readout used in the differentiated moment. -/
theorem nullInsertReport_plus (a b p : UnitInterval) (h : W a.val b.val≠0) (hp : p.val<1) :
    (report (nullInsertSurvival a p) b).val =
      nullInsertMap (report a b).val (1-(report a b).val-(report b a).val) (report b a).val p.val := by
  have hd := (nullInsertDen_pos (report b a) p hp).ne'
  rw [nullInsertMap]
  change force (a.val*(1-p.val)) b.val/(alive (nullInsertSurvival a p) b).val = _
  rw [nullInsertAlive_factor a b p h]
  change _ = (update a.val b.val+(1-update a.val b.val-update b.val a.val)*p.val)/
    nullInsertDen (report b a).val p.val
  unfold update force
  have hs : W b.val a.val=W a.val b.val := by unfold W; ring
  rw [hs]
  change _/(W a.val b.val*_) = _
  field_simp [h,hd]
  unfold W
  ring

/-- Reading the opposite orientation of the same insertion produces the
second Möbius readout. -/
theorem nullInsertReport_minus (a b p : UnitInterval) (h : W a.val b.val≠0) (hp : p.val<1) :
    (report b (nullInsertSurvival a p)).val =
      nullInsertMap (report b a).val (-(report b a).val) (report b a).val p.val := by
  have hd := (nullInsertDen_pos (report b a) p hp).ne'
  rw [nullInsertMap]
  change force b.val (a.val*(1-p.val))/(alive b (nullInsertSurvival a p)).val = _
  have hs : (alive b (nullInsertSurvival a p)).val=(alive (nullInsertSurvival a p) b).val := by
    simp only [alive]
    unfold W
    ring
  rw [hs, nullInsertAlive_factor a b p h]
  change _/(W a.val b.val*_) = (update b.val a.val+(-update b.val a.val)*p.val)/
    nullInsertDen (report b a).val p.val
  unfold update force
  rw [show W b.val a.val=W a.val b.val by unfold W; ring]
  field_simp [h,hd]
  ring

/-- The tilted moment of the aligned readout is the actual insertion
moment whose second derivative is computed above. -/
theorem nullInsertMoment_plus_eq (a b p x : UnitInterval) (s t : ℕ)
    (h : W a.val b.val≠0) (hp : p.val<1) (hx : x.val<1) :
    let U := (report a b).val
    let V := (report b a).val
    nullInsertMoment U (1-U-V) V x.val s t p.val =
      ((alive (nullInsertSurvival a p) b).val/(alive (nullInsertSurvival a x) b).val)*
      (report (nullInsertSurvival a p) b).val^s*(report (nullInsertSurvival a x) b).val^t := by
  dsimp only
  rw [nullInsertAlive_ratio a b p x h, nullInsertReport_plus a b p h hp, nullInsertReport_plus a b x h hx]
  unfold nullInsertMoment
  ring

/-- The same likelihood ratio applies to the opposite readout. -/
theorem nullInsertMoment_minus_eq (a b p x : UnitInterval) (s t : ℕ)
    (h : W a.val b.val≠0) (hp : p.val<1) (hx : x.val<1) :
    let V := (report b a).val
    nullInsertMoment V (-V) V x.val s t p.val =
      ((alive (nullInsertSurvival a p) b).val/(alive (nullInsertSurvival a x) b).val)*
      (report b (nullInsertSurvival a p)).val^s*(report b (nullInsertSurvival a x)).val^t := by
  dsimp only
  rw [nullInsertAlive_ratio a b p x h, nullInsertReport_minus a b p h hp, nullInsertReport_minus a b x h hx]
  unfold nullInsertMoment
  ring

end Response.SATSign

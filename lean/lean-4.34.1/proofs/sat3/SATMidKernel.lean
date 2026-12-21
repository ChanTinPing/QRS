module

public import SATMidSampling
@[expose] public section

/-! The actual inserted pair can have posterior one. The fixed opposite
arm keeps the Möbius denominator positive even at that endpoint. -/

noncomputable section
namespace Response.SATSign.Middle
open MeasureTheory
open ER (UnitInterval)
open SAT
open SATModel.Boundary (regular rate)

def kernel (aligned : Bool) (i : Index) (x p : ℝ) (u : Input) : ℝ :=
  let U := (nullPriorValues u).1
  let V := (nullPriorValues u).2
  if aligned then nullInsertMoment U (1-U-V) V x (i.1+2) i.2 p
  else nullInsertMoment V (-V) V x (i.1+2) i.2 p

def moment (aligned : Bool) (i : Index) (x p : ℝ) : ℝ :=
  ∫ u, kernel aligned i x p u ∂nullPriorArms

def density (i : Index) (w : Arms) : ℝ :=
  like w * mono (i.1+2) i.2 (send w)

private theorem ratio_pos {a b : UnitInterval} (hb : 0 < b.val) :
    W a.val b.val ≠ 0 := by
  rw [show W a.val b.val = W b.val a.val by unfold W; ring]
  exact (W_pos hb a.property.1 a.property.2).ne'

private theorem outputs (a b p : UnitInterval) (hb : 0 < b.val) :
    (report (nullInsertSurvival a p) b).val =
      nullInsertMap (report a b).val (1-(report a b).val-(report b a).val) (report b a).val p.val ∧
    (report b (nullInsertSurvival a p)).val =
      nullInsertMap (report b a).val (-(report b a).val) (report b a).val p.val := by
  rcases p.property.2.eq_or_lt with hp | hp
  · have hv : (report b a).val < 1 := report_lt ((b,b),(a,a)) hb
    have hd : 1-(report b a).val ≠ 0 := (sub_pos.mpr hv).ne'
    have he : (nullInsertSurvival a p).val = 0 := by simp [nullInsertSurvival,hp]
    have h₁ : (report (nullInsertSurvival a p) b).val = 1 := by
      simp [report,update,force,W,he,hb.ne']
    have h₂ : (report b (nullInsertSurvival a p)).val = 0 := by
      simp [report,update,force,he]
    rw [h₁,h₂,hp]
    simp only [nullInsertMap,nullInsertDen,mul_one,one_mul]
    constructor
    · field_simp
      ring
    · simp
  exact ⟨nullInsertReport_plus a b p (ratio_pos hb) hp,
    nullInsertReport_minus a b p (ratio_pos hb) hp⟩

theorem kernel_eq (aligned : Bool) (i : Index) (z u : Input) (hb : 0 < u.2.val) :
    kernel aligned i z.1.val z.2.val u = density i (display aligned (z,u)) := by
  let x := nullInsertSurvival u.1 z.1
  let p := nullInsertSurvival u.1 z.2
  have hp := outputs u.1 u.2 z.2 hb
  have hx := outputs u.1 u.2 z.1 hb
  have he := nullInsertAlive_ratio u.1 u.2 z.2 z.1 (ratio_pos hb)
  have hs (v : UnitInterval) : (alive u.2 v).val = (alive v u.2).val := by
    unfold alive W
    simp only
    ring
  cases aligned
  · change nullInsertMoment (report u.2 u.1).val (-(report u.2 u.1).val) (report u.2 u.1).val
      z.1.val (i.1+2) i.2 z.2.val = (alive u.2 p).val / (alive u.2 x).val *
        ((report u.2 p).val^(i.1+2) * (report u.2 x).val^i.2)
    dsimp only [x,p]
    rw [hs,hs,he,hp.2,hx.2]
    unfold nullInsertMoment
    ring
  · change nullInsertMoment (report u.1 u.2).val
      (1-(report u.1 u.2).val-(report u.2 u.1).val) (report u.2 u.1).val
      z.1.val (i.1+2) i.2 z.2.val = (alive p u.2).val / (alive x u.2).val *
        ((report p u.2).val^(i.1+2) * (report x u.2).val^i.2)
    dsimp only [x,p]
    rw [he,hp.1,hx.1]
    unfold nullInsertMoment
    ring

theorem prior_positive : ∀ᵐ u : Input ∂nullPriorArms, 0 < u.2.val :=
  Measure.quasiMeasurePreserving_snd.ae (regular.safe_arm rate).1

theorem density_meas (i : Index) : Measurable (density i) :=
  like_meas.mul ((mono_cont _ _).measurable.comp send_meas)

theorem density_bound (aligned : Bool) (i : Index) (z u : Input) (hb : 0 < u.2.val) :
    ‖density i (display aligned (z,u))‖ ≤ reciprocal u.2 := by
  let w := display aligned (z,u)
  have hd : u.2.val ≤ denom w := by
    rw [denom,← closed]
    have hh := (lost_limits (before w)).2
    cases aligned
    · exact (le_sub_comm.mp hh.1)
    · exact (le_sub_comm.mp hh.2)
  have h : like w ≤ reciprocal u.2 := by
    have ht : applyVal alive (after w) ≤ 1 := (alive _ _).property.2
    change applyVal alive (after w) / denom w ≤ u.2.val⁻¹
    rw [← one_div]
    exact (div_le_div_of_nonneg_right ht (hb.le.trans hd)).trans (one_div_le_one_div_of_le hb hd)
  let r := send w
  have hp : 0 ≤ mono (i.1+2) i.2 r :=
    mul_nonneg (pow_nonneg r.2.property.1 _) (pow_nonneg r.1.property.1 _)
  have hm : mono (i.1+2) i.2 r ≤ 1 :=
    (mul_le_of_le_one_right (pow_nonneg r.2.property.1 _)
      (pow_le_one₀ r.1.property.1 r.1.property.2)).trans (pow_le_one₀ r.2.property.1 r.2.property.2)
  rw [density,Real.norm_of_nonneg (mul_nonneg (like_nn w) hp)]
  exact (mul_le_of_le_one_right (like_nn w) hm).trans h

end Response.SATSign.Middle

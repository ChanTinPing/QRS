module

public import Response.SAT.Switch
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Reflection
open ER (UnitInterval Law)

def row (x : State) (c d : UnitInterval) :=
  let a := x.1.2.val
  let b := x.2.2.val
  (1-base a b c.val d.val)/2 + total a b c.val d.val * (log (a+b) - log 2/2)

def side (x y : State) := row x y.1.2 y.2.2 / prior x y

theorem row_bound (x : State) (c d : UnitInterval) : |row x c d| ≤ 4 := by
  let a := x.1.2.val
  let b := x.2.2.val
  have ha : a ∈ Set.Icc (0:ℝ) 1 := x.1.2.property
  have hb : b ∈ Set.Icc (0:ℝ) 1 := x.2.2.property
  have hh : total a b c.val d.val ∈ Set.Icc (0:ℝ) 1 := by
    have h := (alive (mult x.1.2 d) (mult x.2.2 c)).property
    change W (a*d.val) (b*c.val) ∈ _ at h
    convert h using 1
    unfold W total
    ring
  have hl := add_nonneg ha.1 hb.1
  have hu : a+b ≤ 2 := by linarith [ha.2,hb.2]
  have hl' : 0 ≤ base a b c.val d.val :=
    div_nonneg (mul_nonneg hl (add_nonneg c.property.1 d.property.1)) zero_le_two
  have hu' : base a b c.val d.val ≤ 2 := by
    unfold base
    linarith [mul_le_mul hu (add_le_add c.property.2 d.property.2)
      (add_nonneg c.property.1 d.property.1) zero_le_two]
  have hle : total a b c.val d.val ≤ a+b := by
    unfold total
    linarith only [mul_le_of_le_one_right ha.1 d.property.2,mul_le_of_le_one_right hb.1 c.property.2,
      mul_nonneg (mul_nonneg (mul_nonneg ha.1 hb.1) c.property.1) d.property.1]
  have hlog : |(a+b)*log (a+b)| ≤ 2 := by
    rw [abs_le]
    constructor
    · linarith [self_sub_one_le_mul_log hl]
    rcases hl.eq_or_lt with he|he
    · rw [← he,zero_mul]; norm_num
    exact (mul_le_of_le_one_right hl (by linarith [log_le_sub_one_of_pos he])).trans hu
  have hz : |total a b c.val d.val * log (a+b)| ≤ 2 := by
    rw [abs_mul,abs_of_nonneg hh.1]
    rw [abs_mul,abs_of_nonneg hl] at hlog
    exact (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans hlog
  have hk := mul_nonneg hh.1 (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
  have hk' := (mul_le_of_le_one_right hh.1
    (by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)] :
      log 2 ≤ 1)).trans hh.2
  change |(1-base a b c.val d.val)/2 + total a b c.val d.val * (log (a+b) - log 2/2)| ≤ 4
  rw [abs_le] at hz ⊢
  constructor <;> linarith only [hz.1,hz.2,hl',hu',hk,hk']

def shift (x : State) (c d : UnitInterval) : UnitInterval :=
  ⟨(row x c d + 4)/8,by
    obtain ⟨ha,hb⟩ := abs_le.mp (row_bound x c d)
    constructor <;> linarith⟩

theorem shift_cont (x : State) : Continuous (Function.uncurry (shift x)) := by
  unfold Function.uncurry shift row total base
  fun_prop

theorem shift_affine (x : State) : AffinePair (shift x) := by
  constructor
  · intro y
    refine ⟨(shift x origin y).val,(shift x fullValue y).val-(shift x origin y).val,?_⟩
    intro z
    simp only [shift,row,total,base,origin,fullValue]
    ring
  intro y
  refine ⟨(shift x y origin).val,(shift x y fullValue).val-(shift x y origin).val,?_⟩
  intro z
  simp only [shift,row,total,base,origin,fullValue]
  ring

theorem side_meas : Measurable (fun p : State × State => side p.1 p.2) := by
  unfold side row prior total base
  fun_prop

theorem side_int {μ ν : Measure State} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : Sound μ) (hn : Sound ν) :
    Integrable (fun p : State × State => side p.1 p.2) (μ.prod ν) := by
  apply ((hm.left.const_mul (4:ℝ)).mul_prod hn.right).mono' side_meas.aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm.live,
    Measure.quasiMeasurePreserving_snd.ae hn.live] with p hx hy
  have hp := mul_pos hx.1 hy.2
  have h := lower_prior p.1 p.2
  rw [norm_eq_abs,side,abs_div,abs_of_pos (hp.trans_le h)]
  apply (div_le_div₀ (by norm_num : (0:ℝ) ≤ 4) (row_bound _ _ _) hp h).trans
  simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
end Response.SAT.Reflection

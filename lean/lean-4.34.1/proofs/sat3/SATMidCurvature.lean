module

public import SATMidTaylor
@[expose] public section

/-! The second derivatives of the two branch observations are nonnegative
on the full closed unit interval for almost every choice of the arms. -/

noncomputable section
namespace Response.SATSign.Middle
open MeasureTheory Set
open SAT
local notation "J" => Icc (0:ℝ) 1

def generator (i : Index) (x p : ℝ) :=
  ((i.1:ℝ)+2)*((i.1:ℝ)+1)*p^i.1*x^i.2

def countSlope (i : Index) (x p : ℝ) := ((i.1:ℝ)+2)*p^(i.1+1)*x^i.2

theorem count_smooth (i : Index) : Smooth (count i) (countSlope i) (generator i) where
  val := by unfold Function.uncurry count; fun_prop
  slope := by
    have hp : Continuous (fun r : ℝ × ℝ => r.2^(i.1+1)) := continuous_snd.pow _
    have hx : Continuous (fun r : ℝ × ℝ => r.1^i.2) := continuous_fst.pow _
    have hs : Continuous (fun r : ℝ × ℝ => ((i.1 : ℝ)+2) * r.2^(i.1+1) * r.1^i.2) :=
      (continuous_const.mul hp).mul hx
    exact hs.continuousOn
  curv := by unfold Function.uncurry generator; fun_prop
  first := by
    intro x _ p _
    simpa only [countSlope,count,Nat.cast_add,Nat.cast_ofNat,Nat.add_sub_cancel,
      show i.1+2-1=i.1+1 by omega] using! (hasDerivAt_pow (i.1+2) p).mul_const (x^i.2)
  second := by
    intro x _ p _
    have h := ((hasDerivAt_pow (i.1+1) p).const_mul ((i.1:ℝ)+2)).mul_const (x^i.2)
    simpa only [generator,countSlope,Nat.cast_add,Nat.cast_one,
      Nat.add_sub_cancel,← mul_assoc] using! h

theorem sampled_input {ν : ChannelLaw} (hcal : Calibrated SATModel.Boundary.prior ν) (i : Index) :
    (∫ w, weighted (generator i) w ∂draw ν) = nullSquaredDefect ν i :=
  ((count_smooth i).average hcal).trans (gap_count hcal i)

private theorem den_pos {v : ℝ} (hv : v ∈ Ico (0:ℝ) 1) {p : ℝ} (hp : p ∈ J) :
    0 < nullInsertDen v p :=
  sub_pos.mpr ((mul_le_of_le_one_left hv.1 hp.2).trans_lt hv.2)

private theorem insert_smooth (a b v : ℝ) (hv : v ∈ Ico (0:ℝ) 1) (j t : ℕ) :
    Smooth (fun x => nullInsertMoment a b v x (j+2) t)
      (fun x => nullInsertFirst a b v x j t) (fun x => nullInsertSecond a b v x j t) := by
  let D (r : ℝ×ℝ) := nullInsertDen v r.2
  let E (r : ℝ×ℝ) := nullInsertDen v r.1
  let G (r : ℝ×ℝ) := nullInsertMap a b v r.2
  let H (r : ℝ×ℝ) := nullInsertMap a b v r.1
  have hD : ContinuousOn D (J ×ˢ J) := by unfold D nullInsertDen; fun_prop
  have hE : ContinuousOn E (J ×ˢ J) := by unfold E nullInsertDen; fun_prop
  have hD₀ (r) (hr : r ∈ J ×ˢ J) : D r ≠ 0 := (den_pos hv hr.2).ne'
  have hE₀ (r) (hr : r ∈ J ×ˢ J) : E r ≠ 0 := (den_pos hv hr.1).ne'
  have hG : ContinuousOn G (J ×ˢ J) := (show ContinuousOn (fun r : ℝ×ℝ => a+b*r.2) (J ×ˢ J)
    by fun_prop).div hD hD₀
  have hH : ContinuousOn H (J ×ˢ J) := (show ContinuousOn (fun r : ℝ×ℝ => a+b*r.1) (J ×ˢ J)
    by fun_prop).div hE hE₀
  have hK := (hH.pow t).div hE hE₀
  have hL : ContinuousOn (fun r => ((j:ℝ)+2)*(b+a*v)/D r) (J ×ˢ J) :=
    continuousOn_const.div hD hD₀
  have hQ : ContinuousOn (fun r => ((j:ℝ)+2)*((j:ℝ)+1)*(b+a*v)^2/(D r)^3) (J ×ˢ J) :=
    continuousOn_const.div (hD.pow 3) (fun r hr => pow_ne_zero 3 (hD₀ r hr))
  exact ⟨(hD.mul (hG.pow (j+2))).mul hK,
    ((continuousOn_const.mul (hG.pow (j+2))).add (hL.mul (hG.pow (j+1)))).mul hK,
    (hQ.mul (hG.pow j)).mul hK,
    fun x _ p hp => nullInsertMoment_hasDerivAt a b v x p j t (den_pos hv hp).ne',
    fun x _ p hp => nullInsertFirst_hasDerivAt a b v x p j t (den_pos hv hp).ne'⟩

def curvature (aligned : Bool) (i : Index) (u : Input) (x p : ℝ) : ℝ :=
  let U := (nullPriorValues u).1
  let V := (nullPriorValues u).2
  if aligned then nullInsertSecond U (1-U-V) V x i.1 i.2 p
  else nullInsertSecond V (-V) V x i.1 i.2 p

theorem V_mem (u : Input) (hu : 0 < u.2.val) :
    (nullPriorValues u).2 ∈ Ico (0:ℝ) 1 :=
  ⟨(nullOrientation u).property.1,report_lt ((u.2,u.2),(u.1,u.1)) hu⟩

theorem kernel_smooth (aligned : Bool) (i : Index) (u : Input) (hu : 0 < u.2.val) :
    ∃ D, Smooth (fun x p => kernel aligned i x p u) D (curvature aligned i u) := by
  let U := (nullPriorValues u).1
  let V := (nullPriorValues u).2
  cases aligned
  · exact ⟨_,insert_smooth V (-V) V (V_mem u hu) i.1 i.2⟩
  · exact ⟨_,insert_smooth U (1-U-V) V (V_mem u hu) i.1 i.2⟩

private theorem second_nn {v : ℝ} (hv : v ∈ Ico (0:ℝ) 1)
    (a b : ℝ) (ha : 0 ≤ a) (hab : 0 ≤ a+b) (j t : ℕ) {x p : ℝ} (hx : x ∈ J) (hp : p ∈ J) :
    0 ≤ nullInsertSecond a b v x j t p := by
  have h (y : ℝ) (hy : y ∈ J) : 0 ≤ nullInsertMap a b v y := by
    apply div_nonneg _ (den_pos hv hy).le
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr hy.2),mul_nonneg hab hy.1]
  have hG := h p hp
  have hH := h x hx
  have hD := den_pos hv hp
  have hE := den_pos hv hx
  unfold nullInsertSecond
  positivity

theorem curvature_nn (aligned : Bool) (i : Index) (u : Input) (hu : 0 < u.2.val)
    {x p : ℝ} (hx : x ∈ J) (hp : p ∈ J) : 0 ≤ curvature aligned i u x p := by
  let U := (nullPriorValues u).1
  let V := (nullPriorValues u).2
  have hv : V ∈ Ico (0:ℝ) 1 := V_mem u hu
  cases aligned
  · exact second_nn hv V (-V) hv.1 (by simp) i.1 i.2 hx hp
  · exact second_nn hv U (1-U-V) (report u.1 u.2).property.1 (by linarith only [hv.2])
      i.1 i.2 hx hp

end Response.SATSign.Middle

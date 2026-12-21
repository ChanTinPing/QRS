module

public import SATMidGaps
@[expose] public section

/-! Taylor sampling on a common probability space for every input and output coordinate. -/

noncomputable section
namespace Response.SATSign.Middle
open MeasureTheory Set
open ER (UnitInterval)
open SAT
local notation "P" => SATModel.Boundary.prior
local notation "J" => Icc (0:ℝ) 1

abbrev Sample := Input × ℝ
def draw (ν : ChannelLaw) : Measure Sample :=
  (pairLaw ν).toMeasure.prod (volume.restrict (Ioc (0:ℝ) 1))

instance draw_prob (ν : ChannelLaw) : IsProbabilityMeasure (draw ν) := by
  have : IsProbabilityMeasure (volume.restrict (Ioc (0:ℝ) 1)) := by
    constructor
    simp
  unfold draw
  infer_instance

def price (w : Sample) : ℝ := (1-w.2)*(w.1.2.val-w.1.1.val)^2
def point (w : Sample) : ℝ := w.1.1.val+w.2*(w.1.2.val-w.1.1.val)
def weighted (F : ℝ → ℝ → ℝ) (w : Sample) := price w * F w.1.1.val (point w)

theorem point_mem (w : Sample) (ht : w.2 ∈ J) : point w ∈ J := by
  obtain ⟨ha,hb⟩ := w.1.1.property
  obtain ⟨hc,hd⟩ := w.1.2.property
  unfold point
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) ha,mul_nonneg ht.1 hc]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hb),
      mul_nonneg ht.1 (sub_nonneg.mpr hd)]

theorem weighted_cont {F : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry F) (J ×ˢ J)) :
    ContinuousOn (weighted F) (univ ×ˢ J) := by
  have hc : Continuous (fun w : Sample => (w.1.1.val,point w)) := by
    unfold point
    fun_prop
  exact (show Continuous price by unfold price; fun_prop).continuousOn.mul
    (hf.comp hc.continuousOn fun w hw => ⟨w.1.1.property,point_mem w hw.2⟩)

theorem weighted_int (ν : ChannelLaw) {F : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry F) (J ×ˢ J)) :
    Integrable (weighted F) (draw ν) := by
  have he : draw ν = ((pairLaw ν).toMeasure.prod (volume : Measure ℝ)).restrict
      (univ ×ˢ Ioc (0:ℝ) 1) := by
    rw [draw,← Measure.prod_restrict,Measure.restrict_univ]
  rw [he]
  exact ((weighted_cont hf).integrableOn_compact (isCompact_univ.prod isCompact_Icc)).mono_set
    (prod_mono (Subset.refl _) Ioc_subset_Icc_self)

structure Smooth (F D H : ℝ → ℝ → ℝ) : Prop where
  val : ContinuousOn (Function.uncurry F) (J ×ˢ J)
  slope : ContinuousOn (Function.uncurry D) (J ×ˢ J)
  curv : ContinuousOn (Function.uncurry H) (J ×ˢ J)
  first : ∀ x ∈ J, ∀ p ∈ J, HasDerivAt (F x) (D x p) p
  second : ∀ x ∈ J, ∀ p ∈ J, HasDerivAt (D x) (H x p) p

variable {ν : ChannelLaw} {F D H : ℝ → ℝ → ℝ}

theorem Smooth.remainder (h : Smooth F D H) (z : Input) :
    (∫ t in Ioc (0:ℝ) 1, weighted H (z,t)) =
      F z.1.val z.2.val - F z.1.val z.1.val - (z.2.val-z.1.val)*D z.1.val z.1.val := by
  let x := z.1.val
  let d := z.2.val-z.1.val
  let f (t : ℝ) := point (z,t)
  let g (t : ℝ) := F x (f t)+(1-t)*d*D x (f t)
  have hd (t : ℝ) : HasDerivAt f d t := by
    simpa only [id,one_mul,f,x,d,point] using! (((hasDerivAt_id t).mul_const d).const_add x)
  have hD (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt g (weighted H (z,t)) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hp := point_mem (z,t) ht
    have ha := (h.first x z.1.property (f t) hp).comp t (hd t)
    have hb := (h.second x z.1.property (f t) hp).comp t (hd t)
    convert ha.add ((((hasDerivAt_id t).const_sub 1).mul_const d).mul hb) using 1
    · rfl
    · change (1-t)*d^2*H x (f t) = D x (f t)*d + ((-1)*d*D x (f t)+(1-t)*d*(H x (f t)*d))
      ring
  have hc : ContinuousOn (fun t => weighted H (z,t)) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (weighted_cont h.curv).comp (f := fun t => (z,t)) (by fun_prop)
      fun _ ht => ⟨mem_univ _,ht⟩
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hD hc.intervalIntegrable]
  simp only [g,f,x,d,point,sub_self,zero_mul,one_mul,add_zero,
    add_sub_cancel,sub_zero]
  ring

theorem Smooth.average (h : Smooth F D H) (hcal : Calibrated P ν) :
    (∫ w, weighted H w ∂draw ν) = gap ν F := by
  let k (a : UnitInterval) := D a.val a.val
  have hk : Continuous k := h.slope.comp_continuous
    (f := fun a : UnitInterval => (a.val,a.val)) (by fun_prop) (fun a => ⟨a.property,a.property⟩)
  have ht : Continuous (fun z : Input => F z.1.val z.2.val - F z.1.val z.1.val) :=
    (h.val.comp_continuous (f := fun z : Input => (z.1.val,z.2.val)) (by fun_prop)
      (fun z => ⟨z.1.property,z.2.property⟩)).sub
        (h.val.comp_continuous (f := fun z : Input => (z.1.val,z.1.val)) (by fun_prop)
          (fun z => ⟨z.1.property,z.1.property⟩))
  have hd : Continuous (fun z : Input => (z.2.val-z.1.val)*k z.1) := by fun_prop
  have he : (∫ z : Input, (z.2.val-z.1.val)*k z.1 ∂(pairLaw ν).toMeasure) = 0 := by
    simp only [sub_mul]
    rw [integral_sub (compact_int (by fun_prop)) (compact_int (by fun_prop)),
      (pair_cal hcal _ hk).2,(pair_cal hcal _
        (show Continuous (fun a : UnitInterval => a.val*k a) by fun_prop)).1,sub_self]
  rw [draw,integral_prod _ (weighted_int ν h.curv)]
  simp only [h.remainder]
  change (∫ z : Input, F z.1.val z.2.val-F z.1.val z.1.val-(z.2.val-z.1.val)*k z.1
    ∂(pairLaw ν).toMeasure) = _
  rw [integral_sub (compact_int ht) (compact_int hd),he,sub_zero]
  rfl

end Response.SATSign.Middle

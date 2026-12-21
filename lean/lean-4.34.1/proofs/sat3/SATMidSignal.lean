module

public import SATMidCurvature
@[expose] public section

/-! Exchange the true prior-arm average with the Taylor sample. -/

noncomputable section
namespace Response.SATSign.Middle
open MeasureTheory Set
open SAT
local notation "P" => SATModel.Boundary.prior

local instance arm_prob : IsProbabilityMeasure nullPriorArms := by
  unfold nullPriorArms; infer_instance

variable {ν : ChannelLaw}

def fixedRead (ν : ChannelLaw) (aligned : Bool) (i : Index) (u : Input) :=
  ∫ z, density i (display aligned (z,u)) ∂(pairLaw ν).toMeasure

theorem fixedRead_int (ν : ChannelLaw) (aligned : Bool) (i : Index) :
    Integrable (fixedRead ν aligned i) nullPriorArms :=
  (display_int (pairLaw ν) aligned i).integral_prod_right

theorem fixedRead_eq (ν : ChannelLaw) (aligned : Bool) (i : Index) :
    (∫ u, fixedRead ν aligned i u ∂nullPriorArms) =
    ∫ z, reportMoment aligned i z ∂(pairLaw ν).toMeasure := by
  rw [funext (report_eq aligned i),← integral_prod _ (display_int (pairLaw ν) aligned i)]
  exact (integral_prod_symm _ (display_int (pairLaw ν) aligned i)).symm

def signal (aligned : Bool) (i : Index) (v : Input × Sample) :=
  weighted (curvature aligned i v.1) v.2

theorem signal_meas (aligned : Bool) (i : Index) : Measurable (signal aligned i) := by
  have h : Measurable (fun v : Input × Sample => nullPriorValues v.1) :=
    nullPriorValues_meas.comp measurable_fst
  have hU := h.fst
  have hV := h.snd
  cases aligned <;> unfold signal weighted price curvature point <;>
    simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    unfold nullInsertSecond nullInsertMap nullInsertDen <;> fun_prop

theorem draw_time (ν : ChannelLaw) : ∀ᵐ w ∂draw ν, w.2 ∈ Icc (0:ℝ) 1 :=
  (show ∀ᵐ w ∂draw ν, w.2 ∈ Ioc (0:ℝ) 1 from
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)).mono
      fun _ ht => Ioc_subset_Icc_self ht

theorem signal_nn (aligned : Bool) (i : Index) (u : Input) (hu : 0 < u.2.val)
    (w : Sample) (ht : w.2 ∈ Icc (0:ℝ) 1) :
    0 ≤ signal aligned i (u,w) :=
  mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _))
    (curvature_nn aligned i u hu w.1.1.property (point_mem w ht))

theorem fixedRead_diff (hcal : Calibrated P ν) (aligned : Bool) (i : Index) :
    ∀ᵐ u ∂nullPriorArms, (∫ w, signal aligned i (u,w) ∂draw ν) =
      fixedRead ν aligned i u - fixedRead (End.blind P) aligned i u := by
  filter_upwards [prior_positive,(display_int (pairLaw ν) aligned i).prod_left_ae,
    (display_int (pairLaw (End.blind P)) aligned i).prod_left_ae] with u hu hi hj
  obtain ⟨D,hD⟩ := kernel_smooth aligned i u hu
  refine (hD.average hcal).trans ?_
  have hm : Measurable (fun z => density i (display aligned (z,u))) :=
    ((density_meas i).comp (display_meas aligned)).comp (measurable_id.prodMk measurable_const)
  rw [← diagonal_law hcal] at hj
  have h' : Integrable (fun x => density i (display aligned (diagonal x,u))) (pairLaw ν).toMeasure :=
    hj.comp_measurable diagonal_meas
  rw [fixedRead,fixedRead,← diagonal_law hcal,integral_map diagonal_meas.aemeasurable
    hm.aestronglyMeasurable,← integral_sub hi h']
  apply integral_congr_ae
  filter_upwards with z
  exact congrArg₂ (· - ·) (kernel_eq aligned i z u hu) (kernel_eq aligned i (diagonal z) u hu)

theorem signal_int (hcal : Calibrated P ν) (aligned : Bool) (i : Index) :
    Integrable (signal aligned i) (nullPriorArms.prod (draw ν)) := by
  refine (integrable_prod_iff (signal_meas aligned i).aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [prior_positive] with u hu
    obtain ⟨_,hD⟩ := kernel_smooth aligned i u hu
    exact weighted_int ν hD.curv
  apply ((fixedRead_int ν aligned i).sub (fixedRead_int (End.blind P) aligned i)).congr
  filter_upwards [prior_positive,fixedRead_diff hcal aligned i] with u hu he
  rw [Pi.sub_apply,← he]
  apply integral_congr_ae
  filter_upwards [draw_time ν] with w hw
  exact (Real.norm_of_nonneg (signal_nn aligned i u hu w hw)).symm

theorem signal_sum (hcal : Calibrated P ν) (aligned : Bool) (i : Index) :
    (∫ w, (∫ u, signal aligned i (u,w) ∂nullPriorArms) ∂draw ν) = gap ν (moment aligned i) := by
  rw [← integral_prod_symm _ (signal_int hcal aligned i),integral_prod _ (signal_int hcal aligned i),
    integral_congr_ae (fixedRead_diff hcal aligned i),
    integral_sub (fixedRead_int ν aligned i) (fixedRead_int (End.blind P) aligned i),
    fixedRead_eq,fixedRead_eq,gap_moment hcal]

end Response.SATSign.Middle

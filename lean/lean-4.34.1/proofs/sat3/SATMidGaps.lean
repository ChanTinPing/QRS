module

public import SATMidKernel
@[expose] public section

/-! Use a single calibrated pair law in both the defect and its response. -/

noncomputable section
namespace Response.SATSign.Middle
open MeasureTheory
open ER (UnitInterval)
open SAT
open SATModel.Boundary (regular rate)
local notation "P" => SATModel.Boundary.prior

variable {ν : ChannelLaw}

theorem pair_cal (hcal : Calibrated P ν) :
    Calibrated (pushScalar mult_cont P P) (pairLaw ν) := hcal.push hcal mult_cont mult_affine

def diagonal (z : Input) : Input := (z.1,z.1)

theorem diagonal_meas : Measurable diagonal := by unfold diagonal; fun_prop

theorem diagonal_law (hcal : Calibrated P ν) :
    (pairLaw ν).toMeasure.map diagonal = (pairLaw (End.blind P)).toMeasure := by
  have hd : ∀ᵐ z ∂(pairLaw (End.blind P)).toMeasure, z.2.val = z.1.val :=
    End.diagonal.push mult_cont End.diagonal.prod (End.blind_eq P) (End.blind_eq P)
  have he : (pairLaw ν).toMeasure.map Prod.fst =
      (pairLaw (End.blind P)).toMeasure.map Prod.fst :=
    (pair_cal hcal).fst.trans (pair_cal (End.blind_cal P)).fst.symm
  let g (x : UnitInterval) : Input := (x,x)
  have hg : Measurable g := by unfold g; fun_prop
  change (pairLaw ν).toMeasure.map (g ∘ Prod.fst) = _
  rw [← Measure.map_map hg measurable_fst,he,Measure.map_map hg measurable_fst]
  apply Eq.trans _ Measure.map_id
  apply Measure.map_congr
  filter_upwards [hd] with z hz
  exact Prod.ext rfl (Subtype.ext hz.symm)

def gap (ν : ChannelLaw) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ z : Input, f z.1.val z.2.val - f z.1.val z.1.val ∂(pairLaw ν).toMeasure

def count (i : Index) (x p : ℝ) := p^(i.1+2) * x^i.2

theorem gap_count (hcal : Calibrated P ν) (i : Index) :
    gap ν (count i) = nullSquaredDefect ν i := by
  let f := mono (i.1+2) i.2
  have hf : Continuous f := mono_cont _ _
  have hd : Continuous (fun z => f (diagonal z)) := hf.comp (by unfold diagonal; fun_prop)
  have he : (∫ z, f (diagonal z) ∂(pairLaw ν).toMeasure) =
      mixed (pairLaw (End.blind P)) (i.1+2) i.2 := by
    rw [mixed,← diagonal_law hcal,integral_map diagonal_meas.aemeasurable hf.aestronglyMeasurable]
  unfold gap
  change (∫ z, f z - f (diagonal z) ∂(pairLaw ν).toMeasure) = _
  rw [integral_sub (compact_int hf) (compact_int hd),he]
  change mixed (pairLaw ν) (i.1+2) i.2 - _ = _
  unfold pairLaw
  rw [mult_mixed,mult_mixed,End.diag_moment (End.blind_cal P) (End.blind_eq P)]
  simp only [nullSquaredDefect,sq]
  rfl

def reportMoment (aligned : Bool) (i : Index) (z : Input) : ℝ :=
  moment aligned i z.1.val z.2.val

theorem report_eq (aligned : Bool) (i : Index) (z : Input) :
    reportMoment aligned i z = ∫ u, density i (display aligned (z,u)) ∂nullPriorArms := by
  apply integral_congr_ae
  exact prior_positive.mono (fun u hu => kernel_eq aligned i z u hu)

local instance prior_prob : IsProbabilityMeasure nullPriorArms := by
  unfold nullPriorArms; infer_instance

theorem report_measurable (aligned : Bool) (i : Index) : Measurable (reportMoment aligned i) := by
  rw [funext (report_eq aligned i)]
  exact (((density_meas i).comp (display_meas aligned)).stronglyMeasurable.integral_prod_right'
    (ν := nullPriorArms)).measurable

theorem display_int (μ : ChannelLaw) (aligned : Bool) (i : Index) :
    Integrable (fun w => density i (display aligned w)) (μ.toMeasure.prod nullPriorArms) := by
  have h : Integrable (fun u : Input => reciprocal u.2) nullPriorArms :=
    (regular.safe_arm rate).2.comp_snd _
  apply (h.comp_snd μ.toMeasure).mono'
    ((density_meas i).comp (display_meas aligned)).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae prior_positive] with w hw
  exact density_bound aligned i w.1 w.2 hw

theorem report_int (μ : ChannelLaw) (aligned : Bool) (i : Index) :
    Integrable (reportMoment aligned i) μ.toMeasure := by
  rw [funext (report_eq aligned i)]
  exact (display_int μ aligned i).integral_prod_left

theorem branch_read (ν : ChannelLaw) (aligned : Bool) (i : Index) :
    (∫ z, reportMoment aligned i z ∂(pairLaw ν).toMeasure) =
    if aligned then read (extend blindArm ν ν) blindArm i
    else read blindArm (extend blindArm ν ν) i := by
  rw [funext (report_eq aligned i),← integral_prod _ (display_int (pairLaw ν) aligned i),
    ← integral_map (display_meas aligned).aemeasurable (density_meas i).aestronglyMeasurable,
    display_law]
  cases aligned <;> rfl

theorem gap_moment (hcal : Calibrated P ν) (aligned : Bool) (i : Index) :
    gap ν (moment aligned i) =
    (∫ z, reportMoment aligned i z ∂(pairLaw ν).toMeasure) -
      ∫ z, reportMoment aligned i z ∂(pairLaw (End.blind P)).toMeasure := by
  have hi := report_int (pairLaw (End.blind P)) aligned i
  rw [← diagonal_law hcal] at hi
  rw [← diagonal_law hcal,integral_map diagonal_meas.aemeasurable
    (report_measurable aligned i).aestronglyMeasurable]
  exact integral_sub (report_int (pairLaw ν) aligned i) (hi.comp_measurable diagonal_meas)

/-- The response is the sum of the two genuine Möbius Jensen gaps under
the same law that produces the squared moment defect. -/
theorem reply_eq (hcal : Calibrated P ν) (i : Index) :
    reply ν i = gap ν (moment true i) + gap ν (moment false i) := by
  rw [gap_moment hcal,gap_moment hcal]
  simp only [branch_read,Bool.false_eq_true,ite_false,ite_true]
  change response blindArm (End.blind P) ν i = _
  unfold response
  ring

end Response.SATSign.Middle

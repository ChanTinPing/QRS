module

public import SATMidAdjoint
@[expose] public section

/-! Integrating the elementary branch operators under the selected prior. -/

noncomputable section
namespace Response.SATSign.Middle
open MeasureTheory
open SAT
open ER (UnitInterval)
open scoped RealInnerProductSpace
attribute [local instance] arm_prob

private def clipped (x : UnitInterval) : Param :=
  ⟨if x.val < 1 then x.val else 0,by
    split
    · exact ⟨x.property.1,by assumption⟩
    · exact ⟨le_rfl,zero_lt_one⟩⟩

private theorem clipped_meas : Measurable clipped := by
  have h : Measurable (fun x : UnitInterval => if x.val < 1 then x.val else 0) :=
    Measurable.ite (measurableSet_lt measurable_subtypeVal measurable_const)
      measurable_subtypeVal measurable_const
  unfold clipped
  exact h.subtype_mk

def readArms (u : Input) : Place :=
  (clipped (report u.1 u.2),clipped (report u.2 u.1))

theorem readArms_meas : Measurable readArms :=
  (clipped_meas.comp report_meas).prodMk (clipped_meas.comp nullOrientation_meas)

theorem readArms_eq :
    ∀ᵐ u ∂nullPriorArms, (readArms u).1.val = (nullPriorValues u).1 ∧
      (readArms u).2.val = (nullPriorValues u).2 := by
  have ha : ∀ᵐ u : Input ∂nullPriorArms, 0 < u.1.val :=
    Measure.quasiMeasurePreserving_fst.ae (SATModel.Boundary.regular.safe_arm SATModel.Boundary.rate).1
  filter_upwards [ha,prior_positive] with u hu hv
  have h₁ : (report u.1 u.2).val < 1 := report_lt ((u.1,u.1),(u.2,u.2)) hu
  have h₂ : (report u.2 u.1).val < 1 := report_lt ((u.2,u.2),(u.1,u.1)) hv
  exact ⟨ite_eq_left h₁,ite_eq_left h₂⟩

def averaged (e : Bool) (r : Place) : Space :=
  ∫ u, turned e (readArms u) r ∂nullPriorArms

theorem turned_int (e : Bool) (r : Place) :
    Integrable (fun u => turned e (readArms u) r) nullPriorArms := by
  apply (integrable_const ‖atom r‖).mono'
    (((turned_cont e r).stronglyMeasurable.comp_measurable readArms_meas).aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun _ => turned_norm e _ r

theorem averaged_coord (e : Bool) (r : Place) (i : Index) :
    averaged e r i = root i * (nullPriorRadialTransfer e r.2.val r.1.val i).re := by
  let L : Space →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : Index => ℝ) 2 i
  change L (∫ u, turned e (readArms u) r ∂nullPriorArms) = _
  rw [← L.integral_comp_comm (turned_int e r),transfer_eq,Complex.ofReal_re,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [readArms_eq] with u hu
  change turned e (readArms u) r i = _
  rw [turned_coord]
  cases e <;> simp only [baseNum,linearNum,curvature,hu.1,hu.2,
    Bool.false_eq_true,ite_false,ite_true]

theorem averaged_inner (e : Bool) (r : Place) (z : Space) :
    ⟪z,averaged e r⟫ = ∫ u, ⟪z,turned e (readArms u) r⟫ ∂nullPriorArms :=
  ((innerSL ℝ z).integral_comp_comm (turned_int e r)).symm

theorem averaged_symm (e : Bool) (r s : Place) :
    ⟪averaged e r,atom s⟫ = ⟪atom r,averaged e s⟫ := by
  rw [real_inner_comm _ (averaged e r),averaged_inner,averaged_inner]
  have he (u : Input) : ⟪atom s,turned e (readArms u) r⟫ =
      ⟪atom r,turned e (mirror e (readArms u)) s⟫ := by
    rw [real_inner_comm _ (atom s),turned_inner]
  simp_rw [he]
  cases e
  · rfl
  · exact integral_prod_swap (fun u : Input => ⟪atom r,turned true (readArms u) s⟫)

theorem averaged_norm (e : Bool) (r : Place) : ‖averaged e r‖ ≤ ‖atom r‖ := by
  apply (norm_integral_le_integral_norm _).trans
  exact (integral_mono (turned_int e r).norm (integrable_const _) (fun u =>
    turned_norm e (readArms u) r)).trans_eq (by simp)

theorem averaged_bound (e : Bool) (z : Space) (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ r, |⟪z,atom r⟫| ≤ ‖atom r‖*t) (r : Place) :
    |⟪z,averaged e r⟫| ≤ ‖atom r‖*t := by
  rw [averaged_inner,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hi : Integrable (fun u => ⟪z,turned e (readArms u) r⟫) nullPriorArms :=
    (innerSL ℝ z).integrable_comp (turned_int e r)
  apply le_trans (integral_mono hi.norm (integrable_const (‖atom r‖*t)) ?_) (le_of_eq (by simp))
  intro u
  apply le_trans _ (mul_le_mul_of_nonneg_right (turned_norm e (readArms u) r) ht)
  change ‖⟪z,turned e (readArms u) r⟫‖ ≤ ‖turned e (readArms u) r‖ * t
  rw [turned,real_inner_smul_right,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

end Response.SATSign.Middle

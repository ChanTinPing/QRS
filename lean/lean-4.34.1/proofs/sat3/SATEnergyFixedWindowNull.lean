module

public import SATEnergyFixedWindowFull
@[expose] public section

/-! Null events on true edge flags remain null at *every* slot in a
reinserted star, not just the distinguished one. The proof pays for
multiplicity before selecting the entrance and makes no uniformity
assumption over the unbounded degree. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

open ReverseReport ReverseReport.Cavity

theorem actual_flags {P : Cavity.Flag → Prop}
    (hm : MeasurableSet {x | P x})
    (h : ∀ s, ∀ᵐ w ∂rootedClauseWarningLaw, P (flag (w,s))) :
    ∀ᵐ w ∂rootedVariableMarkedLaw, ∀ s,∀ i : Fin (originalSignArm w.1 s).1,
      P (vFlag s i.val w) := by
  let f : Cavity.Flag → ℝ≥0∞ := fun x => if P x then 0 else 1
  have hf : Measurable f := Measurable.ite hm measurable_const measurable_const
  have he (s : Bool) : (∫⁻ w,f (flag (w,s)) ∂rootedClauseWarningLaw)=0 :=
    (lintegral_eq_zero_iff (hf.comp (flag_m.comp (measurable_id.prodMk measurable_const)))).mpr
      ((h s).mono fun _ hw => ite_eq_left hw)
  let H := fun s i w => f (vFlag s i w)
  have hH (s i) : Measurable (H s i) := hf.comp (vFlag_m s i)
  have hp := (full_palm f hf).1
  rw [full_edge_integral hf,he,he,zero_add,mul_zero,mul_zero] at hp
  have ha := (lintegral_eq_zero_iff ((armSum_m false (hH false)).add
    (armSum_m true (hH true)))).mp hp
  filter_upwards [ha] with w hw
  change armSum false (H false) w + armSum true (H true) w = 0 at hw
  intro s i
  have hs : armSum s (H s) w = 0 := by
    cases s
    · exact (add_eq_zero.mp hw).1
    · exact (add_eq_zero.mp hw).2
  have hi : H s i.val w ≤ armSum s (H s) w :=
    Finset.single_le_sum (f:=fun j : Fin (originalSignArm w.1 s).1=>H s j.val w)
      (fun _ _ => bot_le) (Finset.mem_univ i)
  by_contra hn
  rw [hs] at hi
  simp [H,f,hn] at hi

theorem rein_all {P : RootVariableWorld → Prop}
    (hm : MeasurableSet {x | P x}) (h : ∀ᵐ w ∂rootedVariableMarkedLaw,P w) :
    ∀ᵐ w ∂rootedClauseWarningLaw,∀ i : Fin (palmDegree w+1),P (rein i.val w) := by
  let f : ℕ → RootVariableWorld → ℝ≥0∞ := fun _ w=> if P w then 0 else 1
  have hf (i) : Measurable (f i) := Measurable.ite hm measurable_const measurable_const
  have he : (∫⁻ w,armSum true f w ∂rootedVariableMarkedLaw)=0 := by
    apply (lintegral_eq_zero_iff (armSum_m true hf)).mpr
    filter_upwards [h] with w hw
    simp [armSum,f,hw]
  have hd : (∫⁻ p,physTotal f p ∂wholeStarLaw) = 0 :=
    (armSum_int true hf).symm.trans he
  rw [rein_palm f hf] at hd
  have h0 := (mul_eq_zero.mp hd).resolve_left (ne_of_gt (ENNReal.ofReal_pos.mpr Boundary.rate_pos))
  let F := fun i w => f i (rein i w)
  have hF (i) : Measurable (F i) := (hf i).comp (rein_m i)
  filter_upwards [(lintegral_eq_zero_iff (addressAverage_measurable hF)).mp h0] with w hw
  intro i
  change (((palmDegree w+1:ℕ):ℝ≥0∞)⁻¹ * ∑ j : Fin (palmDegree w+1),F j.val w) = 0 at hw
  have hz := (mul_eq_zero.mp hw).resolve_left (by simp)
  have hi : F i.val w ≤ ∑ j : Fin (palmDegree w+1),F j.val w :=
    Finset.single_le_sum (f:=fun j : Fin (palmDegree w+1)=>F j.val w)
      (fun _ _ => bot_le) (Finset.mem_univ i)
  by_contra hn
  rw [hz] at hi
  simp [F,f,hn] at hi

theorem rein_flags {P : Cavity.Flag → Prop}
    (hm : MeasurableSet {x | P x})
    (h : ∀ s, ∀ᵐ w ∂rootedClauseWarningLaw, P (flag (w,s))) :
    ∀ᵐ w ∂rootedClauseWarningLaw,∀ i : Fin (palmDegree w+1),∀ s,
      ∀ j : Fin (originalSignArm (rein i.val w).1 s).1,P (vFlag s j.val (rein i.val w)) := by
  refine rein_all ?_ (actual_flags hm h)
  apply Measurable.setOf
  apply Measurable.forall
  intro s
  have he : (fun w : RootVariableWorld => ∀ j : Fin (originalSignArm w.1 s).1,P (vFlag s j.val w)) =
      fun w : RootVariableWorld => ∀ j : ℕ,j < (originalSignArm w.1 s).1 → P (vFlag s j w) :=
    funext fun w => propext ⟨fun H j hj => H ⟨j,hj⟩,fun H j=>H j.val j.isLt⟩
  rw [he]
  apply Measurable.forall
  intro j
  have hl : Measurable (fun w : RootVariableWorld => j < (originalSignArm w.1 s).1) := ((measurable_of_countable (fun n : ℕ=>j<n)).comp
    ((countedDegreeNat_measurable.comp (originalSignArm_measurable s)).comp measurable_fst))
  exact hl.imp ((measurableSet_setOfPred.mp hm).comp (vFlag_m s j))

#print axioms rein_flags
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end

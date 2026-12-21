module

public import SATEnergyPhysicalSlotEnvironment
@[expose] public section

/-! Conditional Palm spine, with the bottom field left as an
arbitrary input. Its law is not yet the pushforward of a labelled
finite tree; it is the exact iid target for that marked deletion. -/
set_option maxHeartbeats 1800000
noncomputable section
open scoped Classical ENNReal
open Set MeasureTheory Filter Response.ER Response.SAT
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport
attribute [local irreducible] actualSlotSquare

abbrev SpineEnv := UnitInterval × (UnitInterval × UnitInterval)
abbrev SpineSlot := Bool × SpineEnv

abbrev Spine : ℕ → Type
  | 0 => Unit
  | n+1 => SpineSlot × Spine n

instance spineMeasurable : (n : ℕ) → MeasurableSpace (Spine n)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | n+1 => @Prod.instMeasurableSpace SpineSlot (Spine n) inferInstance (spineMeasurable n)

def spineSlotLaw : Measure SpineSlot :=
  (2*ENNReal.ofReal Boundary.rate) •
    ((Measure.dirac false + Measure.dirac true).prod (slopeSiblingLaw Boundary.prior Boundary.rate))

instance spineSlotFinite : IsFiniteMeasure spineSlotLaw := by
  unfold spineSlotLaw
  refine ⟨?_⟩
  rw [_root_.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) (measure_lt_top _ _)

def spineLaw : (n : ℕ) → Measure (Spine n)
  | 0 => Measure.dirac ()
  | n+1 => spineSlotLaw.prod (spineLaw n)

instance spineFinite (n : ℕ) : IsFiniteMeasure (spineLaw n) := by
  induction n with
  | zero => change IsFiniteMeasure (Measure.dirac ()); infer_instance
  | succ n ih => change IsFiniteMeasure (spineSlotLaw.prod (spineLaw n)); infer_instance

def spineOut : (n : ℕ) → UnitInterval → Spine n → UnitInterval
  | 0,x,_ => x
  | n+1,x,(u,v) => spineOut n (physicalMarkedReport u.1 x u.2) v

def spineSquare : (n : ℕ) → UnitInterval → Spine n → ℝ≥0∞
  | 0,_,_ => 1
  | n+1,x,(u,v) => actualSlotSquare u.1 x u.2 * spineSquare n (physicalMarkedReport u.1 x u.2) v

theorem measurable_slot_report :
    Measurable (fun p : UnitInterval × SpineSlot => physicalMarkedReport p.2.1 p.1 p.2.2) := by
  have hmap : Measurable (fun p : UnitInterval × SpineSlot => (p.1,p.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  have hT (b : Bool) : Measurable (fun p : UnitInterval × SpineSlot =>
      physicalMarkedReport b p.1 p.2.2) := by
    change Measurable ((fun q : UnitInterval × SpineEnv => physicalMarkedReport b q.1 q.2) ∘
      (fun p : UnitInterval × SpineSlot => (p.1,p.2.2)))
    exact (physicalMarkedReport_measurable b).comp hmap
  have hE : (fun p : UnitInterval × SpineSlot => physicalMarkedReport p.2.1 p.1 p.2.2) =
      (fun p : UnitInterval × SpineSlot => if p.2.1=true then
         physicalMarkedReport true p.1 p.2.2 else physicalMarkedReport false p.1 p.2.2) := by
    funext p
    rcases p with ⟨x,b,z⟩
    cases b <;> rfl
  rw [hE]
  exact Measurable.ite (measurableSet_singleton true |>.preimage measurable_snd.fst) (hT true) (hT false)

theorem measurable_slot_square :
    Measurable (fun p : UnitInterval × SpineSlot => actualSlotSquare p.2.1 p.1 p.2.2) := by
  have he : Measurable (fun p : UnitInterval × SpineSlot => (p.1,p.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  have hT (b : Bool) : Measurable (fun p : UnitInterval × SpineSlot =>
      actualSlotSquare b p.1 p.2.2) := (actualSlotSquare_measurable b).comp he
  have hE : (fun p : UnitInterval × SpineSlot => actualSlotSquare p.2.1 p.1 p.2.2) =
      (fun p : UnitInterval × SpineSlot => if p.2.1=true then
         actualSlotSquare true p.1 p.2.2 else actualSlotSquare false p.1 p.2.2) := by
    funext p
    rcases p with ⟨x,b,z⟩
    cases b <;> rfl
  rw [hE]
  exact Measurable.ite (measurableSet_singleton true |>.preimage measurable_snd.fst) (hT true) (hT false)

theorem spineOut_measurable (n : ℕ) :
    Measurable (fun p : UnitInterval × Spine n => spineOut n p.1 p.2) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    exact ih.comp ((measurable_slot_report.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      measurable_snd.snd)

theorem spineSquare_measurable (n : ℕ) :
    Measurable (fun p : UnitInterval × Spine n => spineSquare n p.1 p.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (measurable_slot_square.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (ih.comp ((measurable_slot_report.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
        measurable_snd.snd))

def conditionalSpineIter (H : UnitInterval→ℝ≥0∞) : ℕ → UnitInterval → ℝ≥0∞
  | 0 => H
  | n+1 => ennActualSquaredStep Boundary.prior Boundary.rate (conditionalSpineIter H n)

theorem conditionalSpineIter_measurable {H : UnitInterval→ℝ≥0∞} (hH : Measurable H)
    (n : ℕ) : Measurable (conditionalSpineIter H n) := by
  induction n with
  | zero => exact hH
  | succ n ih => exact ennActualSquaredStep_measurable _ _ _ ih

theorem conditionalSpine_integral {H : UnitInterval→ℝ≥0∞} (hH : Measurable H)
    (n : ℕ) (x : UnitInterval) :
    (∫⁻ p,spineSquare n x p*H (spineOut n x p) ∂spineLaw n) =
      conditionalSpineIter H n x := by
  induction n generalizing x with
  | zero => simp [spineSquare,spineOut,spineLaw,conditionalSpineIter,Measure.dirac_apply_of_mem (mem_univ ())]
  | succ n ih =>
    let Q := slopeSiblingLaw Boundary.prior Boundary.rate
    let R := conditionalSpineIter H n
    have hG : Measurable (fun p : SpineSlot × Spine n =>
        spineSquare (n+1) x p*H (spineOut (n+1) x p)) :=
      ((spineSquare_measurable (n+1)).comp measurable_prodMk_left).mul
        (hH.comp ((spineOut_measurable (n+1)).comp measurable_prodMk_left))
    rw [spineLaw,lintegral_prod _ hG.aemeasurable]
    have hI (s : SpineSlot) :
        (∫⁻ t,spineSquare (n+1) x (s,t)*H (spineOut (n+1) x (s,t)) ∂spineLaw n) =
          actualWeightedSlot s.1 R x s.2 := by
      change (∫⁻ t,(actualSlotSquare s.1 x s.2*spineSquare n
        (physicalMarkedReport s.1 x s.2) t)*H (spineOut n (physicalMarkedReport s.1 x s.2) t)
        ∂spineLaw n) = _
      simp only [mul_assoc]
      have hf : Measurable (fun t : Spine n => spineSquare n (physicalMarkedReport s.1 x s.2) t *
          H (spineOut n (physicalMarkedReport s.1 x s.2) t)) :=
        ((spineSquare_measurable n).comp measurable_prodMk_left).mul
          (hH.comp ((spineOut_measurable n).comp measurable_prodMk_left))
      rw [lintegral_const_mul _ hf,ih]
      rfl
    simp_rw [hI]
    unfold spineSlotLaw
    rw [lintegral_smul_measure]
    have hS : Measurable (fun p : SpineSlot => actualWeightedSlot p.1 R x p.2) :=
      (measurable_slot_square.comp measurable_prodMk_left).mul
        ((conditionalSpineIter_measurable hH n).comp (measurable_slot_report.comp measurable_prodMk_left))
    rw [lintegral_prod _ hS.aemeasurable,lintegral_add_measure]
    change (2*ENNReal.ofReal Boundary.rate)*
      ((∫⁻ b, (∫⁻ z,actualWeightedSlot b R x z ∂Q) ∂Measure.dirac false)+
        (∫⁻ b, (∫⁻ z,actualWeightedSlot b R x z ∂Q) ∂Measure.dirac true)) = _
    have hB : Measurable (fun b => ∫⁻ z,actualWeightedSlot b R x z ∂Q) := hS.lintegral_prod_right'
    rw [lintegral_dirac' _ hB,lintegral_dirac' _ hB]
    rfl

#print axioms conditionalSpine_integral
end Response.SATModel.ReverseReport


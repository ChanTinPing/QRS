module

public import SATEnergyWholeShapeApproximation
public import SATEnergyBareChildReads
public import Mathlib.MeasureTheory.Function.FactorsThrough
@[expose] public section

/-! Stationary endogeny as an explicit measurable decoder of the
discrete shape stream alone. Reading a labelled actual child commutes
with taking the entire bare shape stream, including fallback shapes. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter Response.ER
namespace Response.SATModel.EnergyBridge

abbrev BareShapeStream := (n : ℕ)→BareShape n

def literalBareStream (p : WholeHalf) : BareShapeStream :=
  fun n => readBareShape n (p n)

theorem literalBareStream_measurable : Measurable literalBareStream :=
  Measurable.of_eval (fun n => (readBareShape_measurable n).comp (measurable_pi_apply n))

theorem actual_stationary_root_shape_decoder :
    ∃ g : BareShapeStream→UnitInterval,Measurable g ∧
      ∀ᵐ p ∂wholeBareLaw,g (literalBareStream p)=p 0 := by
  let read : CoherentHalf→BareShapeStream := fun p n=>coherentBareRead n p
  let CE := coherentHalfLaw[coherentRoot | (inferInstance : MeasurableSpace BareShapeStream).comap read]
  have hCE : Measurable[(inferInstance : MeasurableSpace BareShapeStream).comap read] CE :=
    stronglyMeasurable_condExp.measurable
  obtain ⟨g,hg,he⟩ := hCE.exists_eq_measurable_comp
  let clamp : ℝ→UnitInterval := fun x=>⟨max 0 (min 1 x),le_max_left _ _,
    max_le (by norm_num) (min_le_left _ _)⟩
  have hc : Measurable clamp := (measurable_const.max (measurable_const.min measurable_id)).subtype_mk
  refine ⟨clamp∘g,hc.comp hg,?_⟩
  rw [← coherentHalfLaw_push]
  have hM : MeasurableSet {p : WholeHalf | (clamp∘g) (literalBareStream p)=p 0} :=
    measurableSet_eq_fun ((hc.comp hg).comp literalBareStream_measurable) (measurable_pi_apply 0)
  apply (ae_map_iff measurable_subtypeVal.aemeasurable hM).mpr
  filter_upwards [real_stationary_bare_endogeny] with p hp
  have hp' : (p.val 0).val = g (read p) :=
    hp.trans (congrFun he p)
  apply Subtype.ext
  change max 0 (min 1 (g (read p)))=(p.val 0).val
  rw [← hp',min_eq_right (p.val 0).property.2,max_eq_right (p.val 0).property.1]

def belowBareShape (n : ℕ) (a : HalfAddress) (w : BareShape (n+1)) : BareShape n :=
  pickCounted (readBareShape n (phantomWindow n)) a.2.1 a.2.2 (if a.1 then w.1 else w.2)

theorem belowBareShape_measurable (n : ℕ) (a : HalfAddress) : Measurable (belowBareShape n a) := by
  rcases a with ⟨s,i,b⟩
  cases s
  · exact (pickCounted_measurable (readBareShape n (phantomWindow n)) i b).comp measurable_snd
  · exact (pickCounted_measurable (readBareShape n (phantomWindow n)) i b).comp measurable_fst

theorem belowBareShape_read (n : ℕ) (a : HalfAddress) (w : FieldWindow (n+1)) :
    belowBareShape n a (readBareShape (n+1) w)=readBareShape n (belowRoot n a w) := by
  rcases a with ⟨s,i,b⟩
  cases s
  · exact pickCounted_map _ _ _ _ w.2
  · exact pickCounted_map _ _ _ _ w.1

def childBareStream (a : HalfAddress) (p : BareShapeStream) : BareShapeStream :=
  fun n => belowBareShape n a (p (n+1))

theorem childBareStream_measurable (a : HalfAddress) : Measurable (childBareStream a) :=
  Measurable.of_eval (fun n => (belowBareShape_measurable n a).comp (measurable_pi_apply (n+1)))

theorem childBareStream_true (a : HalfAddress) (p : WholeHalf) :
    childBareStream a (literalBareStream p) = literalBareStream (wholeChild a p) :=
  funext (fun n=>belowBareShape_read n a (p (n+1)))

#print axioms actual_stationary_root_shape_decoder
#print axioms childBareStream_true
end Response.SATModel.EnergyBridge

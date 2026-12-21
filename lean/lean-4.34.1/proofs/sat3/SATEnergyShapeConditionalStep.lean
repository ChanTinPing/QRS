module

public import SATEnergyFixedFrontierArms
public import SATEnergyRawReadFibre
@[expose] public section

/-! A fixed-shape real frontier rebuilt by its two literal signed arms.
The factorization has exactly the same variable-length, ordered arm
space as the actual stationary finite window. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Set Finset Response.ER
namespace Response.SATModel.EnergyBridge

def shapeSlotsAssemble (d : ℕ) (s : BareShape (d+1))
    (z : ShapeSlot d s → FieldWindow d) : FieldWindow (d+1) :=
  (⟨s.1.1,fun i => (z ⟨false,i,false⟩,z ⟨false,i,true⟩)⟩,
   ⟨s.2.1,fun i => (z ⟨true,i,false⟩,z ⟨true,i,true⟩)⟩)

theorem shapeSlotsAssemble_measurable (d : ℕ) (s : BareShape (d+1)) :
    Measurable (shapeSlotsAssemble d s) := by
  apply Measurable.prodMk
  · exact (measurable_sigma_mk_of s.1.1).comp (Measurable.of_eval (fun i =>
      (measurable_pi_apply (⟨false,i,false⟩ : ShapeSlot d s)).prodMk (measurable_pi_apply (⟨false,i,true⟩ : ShapeSlot d s))))
  · exact (measurable_sigma_mk_of s.2.1).comp (Measurable.of_eval (fun i =>
      (measurable_pi_apply (⟨true,i,false⟩ : ShapeSlot d s)).prodMk (measurable_pi_apply (⟨true,i,true⟩ : ShapeSlot d s))))

theorem fixedShapeConditional_step (d : ℕ) (s : BareShape (d+1)) :
    fixedShapeConditional (d+1) s = (fixedArmLaw d s.1).prod (fixedArmLaw d s.2) := by
  let b := fun (sign : Bool) => fun j : Σ _ : Fin (shapeArm d s sign).1,Bool =>
    fixedShapeConditional d (armChildShape d (shapeArm d s sign) j.1 j.2)
  let V := FieldWindow d
  let W := CountedReport (V×V)
  let e := MeasurableEquiv.piCurry (fun (sign : Bool) (_ : Σ _ : Fin (shapeArm d s sign).1,Bool) => V)
  let F := fun (sign : Bool) (z : (Σ _ : Fin (shapeArm d s sign).1,Bool) → V) =>
    (⟨(shapeArm d s sign).1,fun i => (z ⟨i,false⟩,z ⟨i,true⟩)⟩ : W)
  have hF (sign : Bool) : Measurable (F sign) :=
    (measurable_sigma_mk_of _).comp (Measurable.of_eval (fun _ =>
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)))
  let P := fun z : Bool → W => (z false,z true)
  have hP : Measurable P := (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  let M := fun v : ShapeLeaves (d+1) s → UnitInterval =>
    fun j : ShapeSlot d s => fixedWindow d (slotShape d s j) (fun l => v ⟨j,l⟩)
  have hM : Measurable M := Measurable.of_eval
    (fun j => (fixedWindow_measurable d _).comp (Measurable.of_eval (fun _ => measurable_pi_apply _)))
  have he : fixedWindow (d+1) s = shapeSlotsAssemble d s ∘ M := rfl
  unfold fixedShapeConditional
  rw [he,← Measure.map_map (shapeSlotsAssemble_measurable d s) hM,fixedFrontier_split d s]
  change Measure.map (P ∘ (fun x i => F i (x i)) ∘ e)
    (Measure.pi (fun j : ShapeSlot d s => b j.1 j.2))=_
  have hFM : Measurable (fun x : ∀ i : Bool,(Σ _ : Fin (shapeArm d s i).1,Bool) → V =>
      fun i => F i (x i)) :=
    Measurable.of_eval (fun i => (hF i).comp (measurable_pi_apply i))
  rw [← Measure.map_map hP (hFM.comp e.measurable),← Measure.map_map hFM e.measurable]
  have hC : Measure.map e (Measure.pi (fun j : ShapeSlot d s => b j.1 j.2)) =
      Measure.pi (fun i => Measure.pi (b i)) := (piSigma_curry_measures_preserving b).map_eq
  rw [hC]
  have hG (i : Bool) : Measure.map (F i) (Measure.pi (b i)) = fixedArmLaw d (shapeArm d s i) :=
    fixedArm_group d (shapeArm d s i)
  let _ (i : Bool) : IsProbabilityMeasure (Measure.map (F i) (Measure.pi (b i))) :=
    (hG i).symm ▸ fixedArmLaw_probability d (shapeArm d s i)
  rw [show Measure.map (fun x i => F i (x i)) (Measure.pi (fun i => Measure.pi (b i))) =
      Measure.pi (fun i => Measure.map (F i) (Measure.pi (b i))) from
      Measure.pi_map_pi (fun i => (hF i).aemeasurable)]
  simp_rw [hG]
  exact piBool_map_product (fun i => fixedArmLaw d (shapeArm d s i))

theorem measure_pi_scaled {I : Type} [Fintype I] {E : I → Type}
    [∀ i,MeasurableSpace (E i)] (μ : ∀ i, Measure (E i))
    [∀ i,IsProbabilityMeasure (μ i)] (c : I → ℝ≥0∞) (hc : ∀ i,c i ≠ ∞) :
    Measure.pi (fun i => c i • μ i) = (∏ i,c i) • Measure.pi μ := by
  let _ (i : I) : IsFiniteMeasure (c i • μ i) := (μ i).smul_finite (hc i)
  apply Measure.pi_eq
  intro s _
  rw [_root_.smul_apply,Measure.pi_pi, smul_eq_mul, ← Finset.prod_mul_distrib]
  simp only [_root_.smul_apply,smul_eq_mul]

#print axioms fixedShapeConditional_step
#print axioms measure_pi_scaled
end Response.SATModel.EnergyBridge

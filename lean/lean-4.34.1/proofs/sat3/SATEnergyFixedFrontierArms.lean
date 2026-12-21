module

public import SATEnergyShapeFrontier
public import SATEnergyBooleanProduct
public import SATEnergyDependentFrontierProduct
@[expose] public section

/-! Reading the independent genuine leaves of a fixed bare shape may
be done by disjoint slot, then paired child, then the signed arm. -/
noncomputable section
open scoped Classical
open MeasureTheory Set Response.ER
namespace Response.SATModel.EnergyBridge

theorem fixedFrontier_split (d : ℕ) (s : BareShape (d+1)) :
    Measure.map (fun v : ShapeLeaves (d+1) s → UnitInterval =>
      fun j : ShapeSlot d s => fixedWindow d (slotShape d s j) (fun l => v ⟨j,l⟩))
      (fixedFrontier (d+1) s) =
    Measure.pi (fun j : ShapeSlot d s => fixedShapeConditional d (slotShape d s j)) := by
  let f := fun j : ShapeSlot d s => fixedWindow d (slotShape d s j)
  let e := MeasurableEquiv.piCurry (fun (j : ShapeSlot d s) (_ : ShapeLeaves d (slotShape d s j)) => UnitInterval)
  have hf : Measurable (fun x : ∀ j : ShapeSlot d s, ShapeLeaves d (slotShape d s j) → UnitInterval =>
      fun j => f j (x j)) := Measurable.of_eval (fun j => (fixedWindow_measurable d _).comp (measurable_pi_apply j))
  change Measure.map ((fun x j => f j (x j)) ∘ e) (fixedFrontier (d+1) s)=_
  rw [← Measure.map_map hf e.measurable]
  have he := (piSigma_curry_preserving (I:=ShapeSlot d s)
    (J:=fun j => ShapeLeaves d (slotShape d s j))
    Response.SATModel.Boundary.prior.toMeasure).map_eq
  change Measure.map (fun x j => f j (x j)) (Measure.map e (fixedFrontier (d+1) s))=_
  change Measure.map e (fixedFrontier (d+1) s)=
    Measure.pi (fun j => fixedFrontier d (slotShape d s j)) at he
  rw [he]
  exact Measure.pi_map_pi (fun j => (fixedWindow_measurable d (slotShape d s j)).aemeasurable)

def fixedClauseLaw (d : ℕ) (p : ShapesAt d) : Measure (FieldWindow d × FieldWindow d) :=
  (fixedShapeConditional d p.1).prod (fixedShapeConditional d p.2)

instance fixedClauseLaw_probability (d : ℕ) (p : ShapesAt d) : IsProbabilityMeasure (fixedClauseLaw d p) := by
  unfold fixedClauseLaw
  infer_instance

def fixedArmLaw (d : ℕ) (a : CountedReport (ShapesAt d)) :
    Measure (CountedReport (FieldWindow d × FieldWindow d)) :=
  Measure.map (Sigma.mk (β:=fun n : ℕ => Fin n → FieldWindow d × FieldWindow d) a.1)
    (Measure.pi (fun i : Fin a.1 => fixedClauseLaw d (a.2 i)))

instance fixedArmLaw_probability (d : ℕ) (a : CountedReport (ShapesAt d)) :
    IsProbabilityMeasure (fixedArmLaw d a) := by
  constructor
  unfold fixedArmLaw
  rw [Measure.map_apply (measurable_sigma_mk_of a.1) MeasurableSet.univ]
  simp

theorem fixedArm_group (d : ℕ) (a : CountedReport (ShapesAt d)) :
    Measure.map (fun z : (Σ _ : Fin a.1, Bool) → FieldWindow d =>
      (⟨a.1,fun i => (z ⟨i,false⟩,z ⟨i,true⟩)⟩ : CountedReport (FieldWindow d × FieldWindow d)))
      (Measure.pi (fun j : Σ _ : Fin a.1,Bool => fixedShapeConditional d (armChildShape d a j.1 j.2))) =
    fixedArmLaw d a := by
  let V := FieldWindow d
  let q := fun i b => fixedShapeConditional d (armChildShape d a i b)
  let e := MeasurableEquiv.piCurry (fun (_ : Fin a.1) (_ : Bool) => V)
  let P := fun x : Bool → V => (x false,x true)
  have hP : Measurable P := (measurable_pi_apply false).prodMk (measurable_pi_apply true)
  let f := fun x : Fin a.1 → Bool → V => fun i => P (x i)
  have hf : Measurable f := Measurable.of_eval (fun i => hP.comp (measurable_pi_apply i))
  change Measure.map ((Sigma.mk (β:=fun n : ℕ => Fin n → V×V) a.1) ∘ f ∘ e)
    (Measure.pi (fun j : Σ _ : Fin a.1,Bool => q j.1 j.2))=_
  rw [← Measure.map_map (measurable_sigma_mk_of a.1) (hf.comp e.measurable),← Measure.map_map hf e.measurable]
  have hCurry : Measure.map e (Measure.pi (fun j : Σ _ : Fin a.1,Bool => q j.1 j.2)) =
      Measure.pi (fun i => Measure.pi (q i)) := by
    exact (piSigma_curry_measures_preserving (fun i b => q i b)).map_eq
  rw [hCurry]
  have hmap (i : Fin a.1) : Measure.map P (Measure.pi (q i)) = fixedClauseLaw d (a.2 i) :=
    piBool_map_product (q i)
  have instQ (i : Fin a.1) : IsProbabilityMeasure (Measure.map P (Measure.pi (q i))) :=
    (hmap i).symm ▸ inferInstance
  let _ (i : Fin a.1) : IsProbabilityMeasure (Measure.map P (Measure.pi (q i))) := instQ i
  rw [show Measure.map f (Measure.pi (fun i => Measure.pi (q i))) =
      Measure.pi (fun i => Measure.map P (Measure.pi (q i))) from
      Measure.pi_map_pi (fun _ => hP.aemeasurable)]
  simp_rw [hmap]
  rfl

#print axioms fixedFrontier_split
#print axioms fixedArm_group
end Response.SATModel.EnergyBridge

module

public import SATEnergyBareShapeRead
public import SATEnergyMeasuredPoisson
@[expose] public section

/-! The leaves of one literal finite bare shape, with the same signed
positions and clause order as the physical Poisson window. -/
noncomputable section
open scoped Classical
open MeasureTheory Set Response.ER
namespace Response.SATModel.EnergyBridge

abbrev ShapesAt (d : ℕ) := BareShape d × BareShape d

def armChildShape (d : ℕ) (a : CountedReport (ShapesAt d)) (i : Fin a.1) (b : Bool) : BareShape d :=
  if b then (a.2 i).2 else (a.2 i).1

def shapeArm (d : ℕ) (s : BareShape (d+1)) (sign : Bool) : CountedReport (ShapesAt d) :=
  if sign then s.2 else s.1

abbrev ShapeSlot (d : ℕ) (s : BareShape (d+1)) :=
  Σ sign : Bool, Σ _ : Fin (shapeArm d s sign).1, Bool

def slotShape (d : ℕ) (s : BareShape (d+1)) (j : ShapeSlot d s) : BareShape d :=
  armChildShape d (shapeArm d s j.1) j.2.1 j.2.2

@[reducible] def ShapeLeaves : (d : ℕ) → BareShape d → Type
  | 0,_ => Unit
  | d+1,s => Σ j : ShapeSlot d s, ShapeLeaves d (slotShape d s j)

instance shapeLeavesFintype (d : ℕ) (s : BareShape d) : Fintype (ShapeLeaves d s) := by
  induction d with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ d ih =>
    letI : ∀ j : ShapeSlot d s, Fintype (ShapeLeaves d (slotShape d s j)) :=
      fun j => ih _
    exact inferInstanceAs (Fintype (Σ j : ShapeSlot d s,ShapeLeaves d (slotShape d s j)))

def fixedFrontier (d : ℕ) (s : BareShape d) : Measure (ShapeLeaves d s → UnitInterval) :=
  Measure.pi (fun _ => Response.SATModel.Boundary.prior.toMeasure)

instance fixedFrontier_probability (d : ℕ) (s : BareShape d) :
    IsProbabilityMeasure (fixedFrontier d s) := by
  unfold fixedFrontier
  infer_instance

def fixedWindow : (d : ℕ) → (s : BareShape d) → (ShapeLeaves d s → UnitInterval) → FieldWindow d
  | 0,_,v => v ()
  | d+1,s,v =>
    (⟨s.1.1,fun i => (fixedWindow d (s.1.2 i).1 (fun j => v ⟨⟨false,i,false⟩,j⟩),
                    fixedWindow d (s.1.2 i).2 (fun j => v ⟨⟨false,i,true⟩,j⟩))⟩,
    ⟨s.2.1,fun i => (fixedWindow d (s.2.2 i).1 (fun j => v ⟨⟨true,i,false⟩,j⟩),
                    fixedWindow d (s.2.2 i).2 (fun j => v ⟨⟨true,i,true⟩,j⟩))⟩)

theorem fixedWindow_measurable (d : ℕ) (s : BareShape d) : Measurable (fixedWindow d s) := by
  induction d with
  | zero => exact measurable_pi_apply ()
  | succ d ih =>
    have hs (sign : Bool) (i : Fin (shapeArm d s sign).1) (b : Bool) :
        Measurable (fun v : ShapeLeaves (d+1) s → UnitInterval =>
          fixedWindow d (slotShape d s ⟨sign,i,b⟩) (fun j => v ⟨⟨sign,i,b⟩,j⟩)) :=
      (ih _).comp (Measurable.of_eval (fun _ => measurable_pi_apply _))
    exact ((measurable_sigma_mk_of s.1.1).comp
      (Measurable.of_eval (fun i => (hs false i false).prodMk (hs false i true)))).prodMk
      ((measurable_sigma_mk_of s.2.1).comp
      (Measurable.of_eval (fun i => (hs true i false).prodMk (hs true i true))))

theorem fixedWindow_shape (d : ℕ) (s : BareShape d) (v : ShapeLeaves d s → UnitInterval) :
    readBareShape d (fixedWindow d s v)=s := by
  induction d with
  | zero => cases s; rfl
  | succ d ih =>
    obtain ⟨⟨m,s⟩,⟨n,t⟩⟩ := s
    change (Sigma.mk (β:=fun k : ℕ => Fin k → ShapesAt d) m (fun i =>
      (readBareShape d (fixedWindow d (s i).1 (fun j => v ⟨⟨false,i,false⟩,j⟩)),
       readBareShape d (fixedWindow d (s i).2 (fun j => v ⟨⟨false,i,true⟩,j⟩)))),
      Sigma.mk (β:=fun k : ℕ => Fin k → ShapesAt d) n (fun i =>
      (readBareShape d (fixedWindow d (t i).1 (fun j => v ⟨⟨true,i,false⟩,j⟩)),
       readBareShape d (fixedWindow d (t i).2 (fun j => v ⟨⟨true,i,true⟩,j⟩)))))=_
    simp_rw [ih]

def fixedShapeConditional (d : ℕ) (s : BareShape d) : Measure (FieldWindow d) :=
  Measure.map (fixedWindow d s) (fixedFrontier d s)

instance fixedShapeConditional_probability (d : ℕ) (s : BareShape d) :
    IsProbabilityMeasure (fixedShapeConditional d s) := by
  constructor
  unfold fixedShapeConditional
  rw [Measure.map_apply (fixedWindow_measurable d s) MeasurableSet.univ]
  simp

theorem fixedShapeConditional_read (d : ℕ) (s : BareShape d) :
    Measure.map (readBareShape d) (fixedShapeConditional d s)=Measure.dirac s := by
  change Measure.map (readBareShape d) (Measure.map (fixedWindow d s) (fixedFrontier d s))=_
  rw [Measure.map_map (readBareShape_measurable d) (fixedWindow_measurable d s),
    show (readBareShape d) ∘ (fixedWindow d s) = fun _ => s from funext (fixedWindow_shape d s),
    Measure.map_const]
  simp

#print axioms fixedWindow_shape
#print axioms fixedShapeConditional_read
end Response.SATModel.EnergyBridge

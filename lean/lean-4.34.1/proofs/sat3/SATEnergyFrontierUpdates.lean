module

public import SATEnergyFixedSlotRoot
@[expose] public section

/-! Exact coordinate accounting: one leaf changes one and only one
root slot, with its deterministic signed position unchanged. -/
noncomputable section
open scoped Classical
open MeasureTheory Set Response.ER Response.SAT
namespace Response.SATModel.EnergyBridge

def getFixedChild (d : ℕ) (s : BareShape (d+1)) (v : ShapeLeaves (d+1) s→UnitInterval)
    (j : ShapeSlot d s) : FieldWindow d :=
  fixedWindow d (slotShape d s j) (fun l => v ⟨j,l⟩)

def fixedChildField (d : ℕ) (s : BareShape (d+1)) (v : ShapeLeaves (d+1) s→UnitInterval)
    (j : ShapeSlot d s) : UnitInterval :=
  windowField d (getFixedChild d s v j)

theorem fixedWindow_root (d : ℕ) (s : BareShape (d+1)) (v : ShapeLeaves (d+1) s→UnitInterval) :
    windowField (d+1) (fixedWindow (d+1) s v) = fixedSlotRoot d s (fixedChildField d s v) := rfl

theorem getFixedChild_update_same (d : ℕ) (s : BareShape (d+1)) (v : ShapeLeaves (d+1) s→UnitInterval)
    (l : ShapeLeaves (d+1) s) (x : UnitInterval) :
    getFixedChild d s (Function.update v l x) l.1 =
      fixedWindow d (slotShape d s l.1) (Function.update (fun k => v ⟨l.1,k⟩) l.2 x) := by
  unfold getFixedChild
  congr 1
  funext i
  by_cases h : i=l.2
  · subst i
    rw [Function.update_self]
    rw [Function.update_self]
  · rw [Function.update_of_ne h,Function.update_of_ne]
    intro he
    obtain ⟨p,L⟩ := l
    exact h (by injection he)

theorem getFixedChild_update_other (d : ℕ) (s : BareShape (d+1)) (v : ShapeLeaves (d+1) s→UnitInterval)
    (l : ShapeLeaves (d+1) s) (j : ShapeSlot d s) (h : j≠l.1) (x : UnitInterval) :
    getFixedChild d s (Function.update v l x) j=getFixedChild d s v j := by
  unfold getFixedChild
  congr 1
  funext i
  exact Function.update_of_ne (fun e => h (congrArg Sigma.fst e)) _ _

theorem fixedChildField_update (d : ℕ) (s : BareShape (d+1)) (v : ShapeLeaves (d+1) s→UnitInterval)
    (l : ShapeLeaves (d+1) s) (x : UnitInterval) :
    fixedChildField d s (Function.update v l x) =
      Function.update (fixedChildField d s v) l.1 (windowField d
        (fixedWindow d (slotShape d s l.1) (Function.update (fun k => v ⟨l.1,k⟩) l.2 x))) := by
  funext j
  by_cases h : j=l.1
  · subst j
    rw [Function.update_self]
    exact congrArg (windowField d) (getFixedChild_update_same d s v l x)
  · rw [Function.update_of_ne h]
    exact congrArg (windowField d) (getFixedChild_update_other d s v l j h x)

theorem fixedWindow_field_ltOne (d : ℕ) (s : BareShape d) (v : ShapeLeaves d s→UnitInterval)
    (hv : ∀ i,(v i).val<1) : (windowField d (fixedWindow d s v)).val<1 := by
  induction d with
  | zero => exact hv ()
  | succ d ih =>
    rw [fixedWindow_root]
    exact fixedSlotRoot_ltOne d s _ (fun j => ih _ _ (fun i => hv ⟨j,i⟩))

theorem fixedFrontier_ae_ltOne (d : ℕ) (s : BareShape d) :
    ∀ᵐ v ∂fixedFrontier d s,∀ i,(v i).val<1 := by
  apply Filter.eventually_all.2
  intro i
  exact (Measure.tendsto_eval_ae_ae (μ:=fun _ : ShapeLeaves d s =>
    Response.SATModel.Boundary.prior.toMeasure) (i:=i)).eventually
    Response.SATModel.Boundary.in_box.2.1.1

#print axioms fixedChildField_update
#print axioms fixedWindow_field_ltOne
#print axioms fixedFrontier_ae_ltOne
end Response.SATModel.EnergyBridge

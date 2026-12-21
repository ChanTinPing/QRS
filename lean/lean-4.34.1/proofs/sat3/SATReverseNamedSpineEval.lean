module

public import SATReverseNamedSpine
@[expose] public section

/-! Reading the marked cofactor tape in nearest-first order performs
exactly the real finite-tree root recomputation after replacing the
one named leaf. No unmarked leaf or clause is changed. -/
noncomputable section
open scoped Classical ENNReal
open Set Finset MeasureTheory Response.ER Response.SAT
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

theorem spineOut_snoc (n : ℕ) (a : LiteralOuterSpine n) (t : SignedSlotEnvironment) (x : UnitInterval) :
    spineOut (n+1) x (toConditionalSpine (n+1) (literalSpineSnoc n (a,t))) =
      physicalMarkedReport t.1 (spineOut n x (toConditionalSpine n a)) t.2 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      rcases a with ⟨u,v⟩
      change spineOut (n+1) (physicalMarkedReport u.1 x u.2)
          (toConditionalSpine (n+1) (literalSpineSnoc n (v,t))) =
        physicalMarkedReport t.1
          (spineOut n (physicalMarkedReport u.1 x u.2) (toConditionalSpine n v)) t.2
      exact ih v _

def namedNearestSpine (n : ℕ) (s : BareShape n) (v : ShapeLeaves n s→UnitInterval)
    (l : ShapeLeaves n s) : Spine n :=
  toConditionalSpine n (literalSpineReverse n (namedSpine n s v l))

theorem actual_named_spineOut (n : ℕ) (s : BareShape n) (v : ShapeLeaves n s→UnitInterval)
    (l : ShapeLeaves n s) (x : UnitInterval) :
    spineOut n x (namedNearestSpine n s v l) =
      windowField n (fixedWindow n s (Function.update v l x)) := by
  induction n with
  | zero =>
      cases l
      simp [spineOut,fixedWindow,windowField]
  | succ n ih =>
      rcases l with ⟨j,l⟩
      let ws := slotShape n s j
      let a := fixedChildField n s v
      let z := fixedMarkedEnvironment n s a j
      let u := fun i : ShapeLeaves n ws => v ⟨j,i⟩
      let k := windowField n (fixedWindow n ws (Function.update u l x))
      have hSlots : fixedChildField n s (Function.update v ⟨j,l⟩ x)=Function.update a j k :=
        fixedChildField_update n s v ⟨j,l⟩ x
      have hRoot : windowField (n+1) (fixedWindow (n+1) s (Function.update v ⟨j,l⟩ x)) =
          physicalMarkedReport j.1 k z := by
        rw [fixedWindow_root,hSlots,fixedSlotRoot_update]
      let vc := @Function.update (ShapeLeaves (n+1) s) (fun _ => UnitInterval)
        (Classical.decEq _) v ⟨j,l⟩ x
      have hvC : Function.update v ⟨j,l⟩ x=vc :=
        congrArg (fun e => @Function.update _ _ e v ⟨j,l⟩ x) (Subsingleton.elim _ _)
      rw [hvC] at hRoot
      change _=windowField (n+1) (fixedWindow (n+1) s vc)
      refine (Eq.trans ?_ hRoot.symm)
      change spineOut (n+1) x (toConditionalSpine (n+1) (literalSpineSnoc n
         (literalSpineReverse n (namedSpine n ws u l),(j.1,z))))=_
      rw [spineOut_snoc]
      change physicalMarkedReport j.1 (spineOut n x (namedNearestSpine n ws u l)) z=_
      exact congrArg (fun p => physicalMarkedReport j.1 p z) (ih ws u l)

#print axioms actual_named_spineOut
end Response.SATModel.ReverseReport


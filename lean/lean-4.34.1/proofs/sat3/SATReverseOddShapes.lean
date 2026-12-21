module

public import SATReverseNamedHellingerSum
public import SATReverseDoubleRefresh
@[expose] public section

/-! At odd distance the last clause has two terminal variable
children. The pairing is the literal sibling relation on the same
Poisson shape, including shapes with no children. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open Set Finset MeasureTheory Response.ER Response.SAT
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

abbrev OddLeafAddress : (n : ℕ) → BareShape (n+1) → Type
  | 0,s => Σ sign : Bool, Fin (shapeArm 0 s sign).1
  | n+1,s => Σ j : ShapeSlot (n+1) s, OddLeafAddress n (slotShape (n+1) s j)

instance oddLeafAddress_fintype (n : ℕ) (s : BareShape (n+1)) : Fintype (OddLeafAddress n s) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype (Σ sign : Bool, Fin (shapeArm 0 s sign).1))
  | succ n ih =>
    let _ : ∀ j : ShapeSlot (n+1) s,Fintype (OddLeafAddress n (slotShape (n+1) s j)) := fun j => ih _
    exact inferInstanceAs (Fintype (Σ j : ShapeSlot (n+1) s,OddLeafAddress n (slotShape (n+1) s j)))

def oddLeafPair : (n : ℕ) → (s : BareShape (n+1)) →
    (OddLeafAddress n s × Bool) ≃ ShapeLeaves (n+1) s
  | 0,_ => ⟨fun p => ⟨⟨p.1.1,p.1.2,p.2⟩,()⟩,fun q => (⟨q.1.1,q.1.2.1⟩,q.1.2.2),
      fun p => by rcases p with ⟨⟨b,i⟩,a⟩; rfl,fun q => by rcases q with ⟨⟨b,i,a⟩,u⟩; cases u; rfl⟩
  | n+1,s =>
    { toFun := fun p => ⟨p.1.1,oddLeafPair n (slotShape (n+1) s p.1.1) (p.1.2,p.2)⟩
      invFun := fun q =>
        let z := (oddLeafPair n (slotShape (n+1) s q.1)).symm q.2
        (⟨q.1,z.1⟩,z.2)
      left_inv := by
        rintro ⟨⟨j,k⟩,b⟩
        dsimp only
        rw [Equiv.symm_apply_apply]
      right_inv := by
        rintro ⟨j,k⟩
        dsimp only
        rw [Equiv.apply_symm_apply] }

def actualOddResample (n : ℕ) : ℝ≥0∞ :=
  ∑' s : BareShape (n+1),actualShapeMass (n+1) s *
    ∑ j : OddLeafAddress n s,
      doubleLeafFee Boundary.prior.toMeasure (fixedRootScalar (n+1) s)
        (oddLeafPair n s (j,false)) (oddLeafPair n s (j,true))

def actualPairedResample_byShape (n : ℕ) : ℝ≥0∞ :=
  ∑' s : BareShape n,actualShapeMass n s *
    ∑ j : ShapeLeaves n s,singleLeafFee Boundary.prior.toMeasure (fixedRootScalar n s) j

theorem actualOddResample_bound (n : ℕ) :
    actualOddResample n≤2*actualPairedResample_byShape (n+1) := by
  unfold actualOddResample actualPairedResample_byShape
  rw [← ENNReal.tsum_mul_left]
  refine (_root_.tsum_le_tsum (α := ENNReal)) (fun s => ?_)
  rw [mul_left_comm]
  exact mul_le_mul' le_rfl (doubleLeafFee_partition_bound Boundary.prior.toMeasure
    (oddLeafPair n s) (fixedRootScalar_measurable (n+1) s))

#print axioms actualOddResample_bound
end Response.SATModel.ReverseReport


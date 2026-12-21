module

public import SATEnergyActualSlopeMoment
public import SATEnergyActualFrontierSecants
@[expose] public section

/-! The exact square derivative sum over the literal fixed-shape
frontier is the same statistic as the annealed Poisson mark recursion. -/
set_option maxHeartbeats 950000
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Set Finset Response.ER Response.SAT
namespace Response.SATModel.EnergyBridge

def physicalSlotBase {X : Type} (f : X→UnitInterval) (p q : PhysicalArmPacket X) (j : Fin p.1) :
    UnitInterval×UnitInterval :=
  (physicalArmApart j (fun i => (f (p.2 i).1,f (p.2 i).2)),fieldArmRead f q)

def physicalMarkedClauseSq {X : Type} (f : X→UnitInterval) (B : X→ℝ≥0∞)
    (negative : Bool) (p q : PhysicalArmPacket X) (j : Fin p.1) : ℝ≥0∞ :=
  B (p.2 j).1*actualSlotSquare negative (f (p.2 j).1) (f (p.2 j).2,physicalSlotBase f p q j) +
  B (p.2 j).2*actualSlotSquare negative (f (p.2 j).2) (f (p.2 j).1,physicalSlotBase f p q j)

theorem sideMarkedRead_literal_sum {X : Type} (f : X→UnitInterval) (B : X→ℝ≥0∞)
    (negative : Bool) (p q : PhysicalArmPacket X) :
    sideMarkedRead (weightedSlotBoth f B negative (fun _ => 1)) (p,q) =
      ∑ j : Fin p.1, physicalMarkedClauseSq f B negative p q j := by
  obtain ⟨n,a⟩ := p
  cases n with
  | zero => simp [sideMarkedRead,countedMark]
  | succ n =>
    unfold sideMarkedRead countedMark
    apply Finset.sum_congr rfl
    intro j _
    have he : (fieldArmRead f ⟨n,Fin.removeNth j a⟩,fieldArmRead f q) =
        physicalSlotBase f ⟨n+1,a⟩ q j := by
      apply Prod.ext
      · exact (physicalArmApart_remove j (fun i => (f (a i).1,f (a i).2))).symm
      · rfl
    simp only [weightedSlotBoth,weightedSlotOne,actualWeightedSlot,mul_one,Prod.swap,
      physicalMarkedClauseSq,he]

theorem fixedLeafSquare_step (n : ℕ) (s : BareShape (n+1)) (v : ShapeLeaves (n+1) s→UnitInterval)
    (j : ShapeSlot n s) (i : ShapeLeaves n (slotShape n s j)) :
    fixedLeafSquare (n+1) s v ⟨j,i⟩ =
      actualSlotSquare j.1 (fixedChildField n s v j) (fixedMarkedEnvironment n s (fixedChildField n s v) j) *
        fixedLeafSquare n (slotShape n s j) (fun k => v ⟨j,k⟩) i := by
  unfold fixedLeafSquare actualSlotSquare
  conv_lhs => rw [fixedPhysicalLeafSlope]
  rw [mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]

def shapeSidePacket (n : ℕ) (s : BareShape (n+1)) (v : ShapeLeaves (n+1) s→UnitInterval)
    (negative : Bool) : PhysicalArmPacket (FieldWindow n) :=
  ⟨(shapeArm n s negative).1,fun j => (getFixedChild n s v ⟨negative,j,false⟩,
    getFixedChild n s v ⟨negative,j,true⟩)⟩

theorem shapeSidePacket_slot (n : ℕ) (s : BareShape (n+1)) (v : ShapeLeaves (n+1) s→UnitInterval)
    (sign bit : Bool) (B : FieldWindow n→ℝ≥0∞) (i : Fin (shapeArm n s sign).1) :
    B (getFixedChild n s v ⟨sign,i,bit⟩)*
        actualSlotSquare sign (fixedChildField n s v ⟨sign,i,bit⟩)
          (fixedMarkedEnvironment n s (fixedChildField n s v) ⟨sign,i,bit⟩) =
      (if bit then
         B ((shapeSidePacket n s v sign).2 i).2 *
          actualSlotSquare sign (windowField n ((shapeSidePacket n s v sign).2 i).2)
            (windowField n ((shapeSidePacket n s v sign).2 i).1,
              physicalSlotBase (windowField n) (shapeSidePacket n s v sign) (shapeSidePacket n s v (!sign)) i)
       else
         B ((shapeSidePacket n s v sign).2 i).1 *
          actualSlotSquare sign (windowField n ((shapeSidePacket n s v sign).2 i).1)
            (windowField n ((shapeSidePacket n s v sign).2 i).2,
              physicalSlotBase (windowField n) (shapeSidePacket n s v sign) (shapeSidePacket n s v (!sign)) i)) := by
  cases bit <;> rfl

theorem fixedLeafMass_eq_sum (n : ℕ) (s : BareShape n) (v : ShapeLeaves n s→UnitInterval) :
    trueLeafSlopeMass n (fixedWindow n s v) = ∑ l,fixedLeafSquare n s v l := by
  induction n with
  | zero => simp [trueLeafSlopeMass,fixedLeafSquare,fixedPhysicalLeafSlope]
  | succ n ih =>
    let B := trueLeafSlopeMass n
    let p := shapeSidePacket n s v false
    let q := shapeSidePacket n s v true
    have he : fixedWindow (n+1) s v=(p,q) := rfl
    change bothSignedMarkedRead (windowField n) B (fun _ => 1) (fixedWindow (n+1) s v)=_
    rw [he]
    unfold bothSignedMarkedRead
    rw [show (p,q).swap=(q,p) from rfl,sideMarkedRead_literal_sum,sideMarkedRead_literal_sum]
    rw [Fintype.sum_sigma]
    simp_rw [fixedLeafSquare_step,← Finset.mul_sum,← ih]
    rw [Fintype.sum_sigma,Fintype.sum_bool]
    conv_rhs => rw [add_comm]
    congr 1
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Fintype.sum_bool]
      conv_rhs => rw [add_comm]
      change physicalMarkedClauseSq (windowField n) B false p q j =
        _*B (getFixedChild n s v ⟨false,j,false⟩)+_*B (getFixedChild n s v ⟨false,j,true⟩)
      rw [mul_comm _ (B (getFixedChild n s v ⟨false,j,false⟩)),
        mul_comm _ (B (getFixedChild n s v ⟨false,j,true⟩)),
        shapeSidePacket_slot n s v false false B j, shapeSidePacket_slot n s v false true B j]
      rfl
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Fintype.sum_bool]
      conv_rhs => rw [add_comm]
      change physicalMarkedClauseSq (windowField n) B true q p j =
        _*B (getFixedChild n s v ⟨true,j,false⟩)+_*B (getFixedChild n s v ⟨true,j,true⟩)
      rw [mul_comm _ (B (getFixedChild n s v ⟨true,j,false⟩)),
        mul_comm _ (B (getFixedChild n s v ⟨true,j,true⟩)),
        shapeSidePacket_slot n s v true false B j, shapeSidePacket_slot n s v true true B j]
      rfl

#print axioms sideMarkedRead_literal_sum
#print axioms fixedLeafMass_eq_sum
end Response.SATModel.EnergyBridge

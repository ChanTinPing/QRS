module

public import SATReverseActualFixedLeaf
public import SATEnergyFixedLeafMass
@[expose] public section

/-! A literal marked read is exactly a sum over the named physical
frontier leaves, with their real off-path coefficient lists. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open Set Finset MeasureTheory Response.ER Response.SAT
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def literalClauseRead {X : Type} (f : X → UnitInterval)
    (G : X × SignedSlotEnvironment → ℝ≥0∞) (sign : Bool)
    (p q : PhysicalArmPacket X) (j : Fin p.1) : ℝ≥0∞ :=
  G ((p.2 j).1,sign,f (p.2 j).2,physicalSlotBase f p q j) +
    G ((p.2 j).2,sign,f (p.2 j).1,physicalSlotBase f p q j)

theorem literal_side_sum {X : Type} (f : X → UnitInterval)
    (G : X × SignedSlotEnvironment → ℝ≥0∞) (sign : Bool) (p q : PhysicalArmPacket X) :
    sideMarkedRead (bothLiteralSlotReads f (fun z => G (z.1,sign,z.2))) (p,q) =
      ∑ j : Fin p.1,literalClauseRead f G sign p q j := by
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
    simp only [bothLiteralSlotReads,oneLiteralSlotRead,Prod.swap,literalClauseRead,he]

def namedSpine : (n : ℕ) → (s : BareShape n) → (ShapeLeaves n s → UnitInterval) →
    ShapeLeaves n s → LiteralOuterSpine n
  | 0,_,_,_ => ()
  | n+1,s,v,⟨j,i⟩ => ((j.1,fixedMarkedEnvironment n s (fixedChildField n s v) j),
      namedSpine n (slotShape n s j) (fun k => v ⟨j,k⟩) i)

theorem actual_literal_read_named (n : ℕ) (s : BareShape n) (v : ShapeLeaves n s→UnitInterval)
    (G : UnitInterval×LiteralOuterSpine n→ℝ≥0∞) :
    literalSpineRead n G (fixedWindow n s v) = ∑ l,G (v l,namedSpine n s v l) := by
  induction n with
  | zero => simp [literalSpineRead,namedSpine,fixedWindow]
  | succ n ih =>
    let B : FieldWindow n×SignedSlotEnvironment → ℝ≥0∞ := fun p =>
      literalSpineRead n (fun q => G (q.1,p.2,q.2)) p.1
    let p := shapeSidePacket n s v false
    let q := shapeSidePacket n s v true
    have he : fixedWindow (n+1) s v=(p,q) := rfl
    change literalSignedSlotRead (windowField n) B (fixedWindow (n+1) s v)=_
    rw [he]
    unfold literalSignedSlotRead
    rw [show (p,q).swap=(q,p) from rfl,literal_side_sum,literal_side_sum]
    rw [Fintype.sum_sigma]
    rw [Fintype.sum_sigma,Fintype.sum_bool]
    conv_rhs => rw [add_comm]
    congr 1
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Fintype.sum_bool]
      conv_rhs => rw [add_comm]
      unfold literalClauseRead B
      congr 1
      · exact ih (slotShape n s ⟨false,j,false⟩) (fun k => v ⟨⟨false,j,false⟩,k⟩) _
      · exact ih (slotShape n s ⟨false,j,true⟩) (fun k => v ⟨⟨false,j,true⟩,k⟩) _
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Fintype.sum_bool]
      conv_rhs => rw [add_comm]
      unfold literalClauseRead B
      congr 1
      · exact ih (slotShape n s ⟨true,j,false⟩) (fun k => v ⟨⟨true,j,false⟩,k⟩) _
      · exact ih (slotShape n s ⟨true,j,true⟩) (fun k => v ⟨⟨true,j,true⟩,k⟩) _

#print axioms actual_literal_read_named
end Response.SATModel.ReverseReport


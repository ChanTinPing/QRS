module

public import SATEnergyStaticVisitNames
@[expose] public section

/-! From the visit-labelled bipartite port transcript read the actual clause
literal rows. The Boolean sign belongs to the variable-side physical port. -/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge

abbrev NamedLiteral := (ℕ × Fin 3) × (ℕ × Bool)

variable {X : Type} {n u p : ℕ} (v : Inventory p u) (tape : Fin n → X)

def namedLiteralOf (e : NamedMarkEdge X u) : Option NamedLiteral :=
  match e.1.2.1,e.2.2.1 with
  | false,true => some ((e.1.1,(finProdFinEquiv.symm e.1.2.2.2).2),
      (e.2.1,(v (finProdFinEquiv.symm e.2.2.2.2)).2))
  | true,false => some ((e.2.1,(finProdFinEquiv.symm e.2.2.2.2).2),
      (e.1.1,(v (finProdFinEquiv.symm e.1.2.2.2)).2))
  | _,_ => none

theorem namedLiteralOf_actualLeftRight (names : List (MacroOwner n u p))
    (a b : Fin n×Fin (u*3)) :
    namedLiteralOf v (namedPhysicalEdge v tape names (Sum.inl a,Sum.inr b)) =
      some ((visitNumber names (macroOwnerOf v (Sum.inl a)),(finProdFinEquiv.symm a.2).2),
        (visitNumber names (macroOwnerOf v (Sum.inr b)),(v (finProdFinEquiv.symm b.2)).2)) := rfl

theorem namedLiteralOf_actualRightLeft (names : List (MacroOwner n u p))
    (a b : Fin n×Fin (u*3)) :
    namedLiteralOf v (namedPhysicalEdge v tape names (Sum.inr b,Sum.inl a)) =
      some ((visitNumber names (macroOwnerOf v (Sum.inl a)),(finProdFinEquiv.symm a.2).2),
        (visitNumber names (macroOwnerOf v (Sum.inr b)),(v (finProdFinEquiv.symm b.2)).2)) := rfl

theorem actualLeftSocket_of_same_owner_port (a b : Fin n×Fin (u*3))
    (ho : macroOwnerOf v (Sum.inl a)=macroOwnerOf v (Sum.inl b))
    (hp : (finProdFinEquiv.symm a.2).2=(finProdFinEquiv.symm b.2).2) : a=b := by
  apply Prod.ext
  · exact congrArg (fun z : MacroOwner n u p => z.1) ho
  · apply finProdFinEquiv.symm.injective
    apply Prod.ext
    · exact Sum.inl.inj (congrArg Prod.snd ho)
    · exact hp

theorem actualRightSocket_word_hard_same_owner (a b : Fin n×Fin (u*3))
    (ho : macroOwnerOf v (Sum.inr a)=macroOwnerOf v (Sum.inr b))
    (hardWord : X → Fin p → Option Bool) :
    hardWord (tape a.1) (v (finProdFinEquiv.symm a.2)).1 =
      hardWord (tape b.1) (v (finProdFinEquiv.symm b.2)).1 := by
  have hi : a.1=b.1 := congrArg (fun z : MacroOwner n u p => z.1) ho
  have hj : (v (finProdFinEquiv.symm a.2)).1=(v (finProdFinEquiv.symm b.2)).1 :=
    Sum.inr.inj (congrArg Prod.snd ho)
  rw [hi,hj]

#print axioms namedLiteralOf_actualLeftRight
#print axioms actualLeftSocket_of_same_owner_port
end Response.SATModel.EnergyBridge

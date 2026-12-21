module

public import SATEnergyMacroSocketQueue
@[expose] public section

/-!
# Every next address is recovered from a side, a whole word and one local position

Dropping the original macro copy number from a socket does not change
the color or the ordered positions of its owner's ports. This is the
finite geometry behind the ideal marked transition; no independence
of the actual previously examined macros is assumed.
-/
noncomputable section
open scoped Classical
open Finset Response.ER Response.SATGraph Response.SATGraph.Bipartite Response.SATGraph.Slate
namespace Response.SATModel.EnergyBridge

abbrev SideMark (X : Type) (u : ℕ) := Bool × (X × Fin (u*3))

variable {X : Type} {n u p : ℕ}

def sideMark (tape : Fin n → X) : MacroSocket n u → SideMark X u
  | Sum.inl (i,r) => (false,tape i,r)
  | Sum.inr (i,r) => (true,tape i,r)

def localMarks (v : Inventory p u) (m : SideMark X u) : List (SideMark X u) :=
  if m.1 then
    ((List.ofFn (fun r : Fin (u*3) => r)).filter
      (fun r => decide ((v (finProdFinEquiv.symm r)).1=(v (finProdFinEquiv.symm m.2.2)).1))).map
      (fun r => (true,m.2.1,r))
  else
    List.ofFn (fun j : Fin 3 => (false,m.2.1,finProdFinEquiv ((finProdFinEquiv.symm m.2.2).1,j)))

theorem actualOwnerList_mark (v : Inventory p u) (tape : Fin n → X) (s : MacroSocket n u) :
    (macroOwnerSockets v (macroOwnerOf v s)).map (sideMark tape) =
      localMarks v (sideMark tape s) := by
  rcases s with ⟨i,r⟩|⟨i,r⟩
  · simp [macroOwnerOf,macroOwnerSockets,sideMark,localMarks]
  · simp [macroOwnerOf,macroOwnerSockets,sideMark,localMarks,List.map_map,Function.comp_def]

theorem actualOwnerMark_eq_iff (v : Inventory p u) (tape : Fin n → X)
    (s y : MacroSocket n u) (h : macroOwnerOf v s=macroOwnerOf v y) :
    sideMark tape s=sideMark tape y ↔ s=y := by
  rcases s with ⟨i,r⟩|⟨i,r⟩ <;> rcases y with ⟨j,t⟩|⟨j,t⟩
  · have h₁ := congrArg Prod.fst h
    change i=j at h₁
    subst j
    simp [sideMark]
  · have hh := congrArg (fun o : MacroOwner n u p => o.2) h
    simp [macroOwnerOf] at hh
  · have hh := congrArg (fun o : MacroOwner n u p => o.2) h
    simp [macroOwnerOf] at hh
  · have h₁ := congrArg Prod.fst h
    change i=j at h₁
    subst j
    simp [sideMark]

section Colors
variable {A D : Type} [Fintype A] [Fintype X]

def markColour (G : Garden A X D (u*3)) (z : SideMark X u) : Bool×A :=
  (z.1,if z.1 then G.right z.2.1 z.2.2 else G.left z.2.1 z.2.2)

theorem actual_sourceColour_mark (G : Garden A X D (u*3)) (tape : Fin n → X) (s : MacroSocket n u) :
    col (book G.left tape) (book G.right tape) s=markColour G (sideMark tape s) := by
  cases s <;> rfl
end Colors

#print axioms actualOwnerList_mark
#print axioms actualOwnerMark_eq_iff
#print axioms actual_sourceColour_mark
end Response.SATModel.EnergyBridge

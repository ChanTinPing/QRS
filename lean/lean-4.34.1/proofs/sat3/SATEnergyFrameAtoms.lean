module

public import SATEnergyRedrawWords
@[expose] public section

/-! Whole ordered word counts in the physical table. Isolate trimming
does not touch a single word of positive arity; in particular the
singleton deficit rows must still be counted. -/
noncomputable section
open scoped Classical ENNReal Topology
open Finset MeasureTheory Filter Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn

def copies {A T : Type} [Fintype T] (c : T → ℕ) (r : T → CountedReport A)
    (a : CountedReport A) : ℕ :=
  ∑ t ∈ univ.filter (fun i => r i = a), c t

theorem copies_card {A T : Type} [Fintype T] (c : T → ℕ) (r : T → CountedReport A)
    (a : CountedReport A) :
    Nat.card {v : CountedWordRows c // r v.1 = a} = copies c r a := by
  unfold copies
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,Fintype.sum_sigma,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : r i = a <;> simp [h]

theorem copies_variable {A T : Type} [Fintype T] (c : T → ℕ) (r : T → CountedReport A)
    (S : Finset (VariableRows c)) (h : ∀ x ∈ S, varRowDegree c r x = 0)
    (a : CountedReport A) (ha : 0 < a.1) :
    Nat.card {v : RetainedRows S // r v.val.1 = a} = copies c r a := by
  rw [← copies_card]
  let e : {v : RetainedRows S // r v.val.1 = a} ≃ {v : CountedWordRows c // r v.1 = a} :=
    { toFun := fun v => ⟨v.val.val,v.property⟩
      invFun := fun v => ⟨⟨v.val, fun hv => by
        have hh : (r v.val.1).1 = 0 := h v.val hv
        rw [v.property] at hh
        exact ha.ne' hh⟩,v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

theorem copies_clause {A T : Type} [Fintype T] (c : T → ℕ) (r : T → CountedReport A)
    (h3 : ∀ t, (r t).1 = 3) (a : CountedReport A) :
    Nat.card {i : Fin (integerMacroCount c) //
      (⟨3, fun k => clauseTableColour c r h3 (i,k)⟩ : CountedReport A) = a} = copies c r a := by
  rw [← copies_card]
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Fintype.equivFin (CountedWordRows c)).symm
  intro i
  let t := ((Fintype.equivFin (CountedWordRows c)).symm i).1
  have h (u : CountedReport A) (hu : u.1 = 3) :
      (⟨3,fun k => u.2 (finCongr hu.symm k)⟩ : CountedReport A) = u := by
    rcases u with ⟨n,p⟩
    change n = 3 at hu
    subst n
    rfl
  exact iff_of_eq (congrArg (fun b => b = a) (h (r t) (h3 t)))

namespace Frame
variable {Y : Type} [Fintype Y] (s : Frame Y)
def clCount (w : CountedReport (Bool × Y)) :=
  Nat.card {i : Fin s.u // (⟨3, fun k => (s.clauseWord i k).val⟩ : CountedReport (Bool × Y)) = w}
def vrCount (w : CountedReport (Bool × Y)) :=
  Nat.card {i : s.V // (⟨s.deg i, fun k => (s.variableWord i k).val⟩ : CountedReport (Bool × Y)) = w}
end Frame

theorem clCount_table {Y C V : Type} [Fintype Y] [Fintype C] [Fintype V]
    (nc : C → ℕ) (c : C → CountedReport (Bool × Y)) (h3 : ∀ t, (c t).1 = 3)
    (nv : V → ℕ) (v : V → CountedReport (Bool × Y)) [NeZero (integerMacroCount nc)]
    (S : Finset (VariableRows nv)) (hIso : ∀ x ∈ S, varRowDegree nv v x = 0)
    (hBal : ∀ a, (∑ t, nc t * finitePortCount (c t) a) = ∑ t, nv t * finitePortCount (v t) a)
    (hfit : (Nat.card (RetainedRows S) : ℝ) * Boundary.density ≤ integerMacroCount nc)
    (a : CountedReport (Bool × Y)) :
    (tableFrame nc c h3 nv v S hIso hBal hfit).clCount a = copies nc c a := by
  simp only [Frame.clCount,Frame.clauseWord_val]
  exact copies_clause nc c h3 a

theorem vrCount_table {Y C V : Type} [Fintype Y] [Fintype C] [Fintype V]
    (nc : C → ℕ) (c : C → CountedReport (Bool × Y)) (h3 : ∀ t, (c t).1 = 3)
    (nv : V → ℕ) (v : V → CountedReport (Bool × Y)) [NeZero (integerMacroCount nc)]
    (S : Finset (VariableRows nv)) (hIso : ∀ x ∈ S, varRowDegree nv v x = 0)
    (hBal : ∀ a, (∑ t, nc t * finitePortCount (c t) a) = ∑ t, nv t * finitePortCount (v t) a)
    (hfit : (Nat.card (RetainedRows S) : ℝ) * Boundary.density ≤ integerMacroCount nc)
    (a : CountedReport (Bool × Y)) (ha : 0 < a.1) :
    (tableFrame nc c h3 nv v S hIso hBal hfit).vrCount a = copies nv v a := by
  simp only [Frame.vrCount,Frame.variableWord_val]
  exact copies_variable nv v S hIso a ha

#print axioms clCount_table
#print axioms vrCount_table
end Response.SATModel.EnergyBridge.WindowTrace

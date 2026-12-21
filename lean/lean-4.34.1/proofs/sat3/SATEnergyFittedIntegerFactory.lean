module

public import SATEnergyIsolateSocketTrim
@[expose] public section

/-! Assemble an actual fixed macro from exact integer word counts and a
certificate of isolate-only population fit. The returned PaperFactory
has the old random physical sampling, not a deterministic pairing. -/

noncomputable section
open scoped Classical BigOperators
open Finset Set Response.ER Response.SATGraph
namespace Response.SATModel.CensusReturn

open EnergyBridge

variable {A C V : Type} [Fintype A] [Fintype C] [Fintype V]
variable (clauseCount : C → ℕ) (clauseWord : C → CountedReport A)
variable (h3 : ∀ t, (clauseWord t).1 = 3)
variable (varCount : V → ℕ) (varWord : V → CountedReport A)

abbrev ClauseRows := CountedWordRows clauseCount
abbrev VariableRows := CountedWordRows varCount
abbrev integerMacroCount := Fintype.card (ClauseRows clauseCount)

def clauseTableColour (i : Ports (integerMacroCount clauseCount)) : A :=
  countedWordPortColour clauseCount clauseWord (countedClausePortsEquiv clauseCount clauseWord h3 i)

omit [Fintype A] in
theorem clauseTableColour_count (a : A) :
    Nat.card { i // clauseTableColour clauseCount clauseWord h3 i = a } =
      ∑ t, clauseCount t * finitePortCount (clauseWord t) a := by
  have h : Nat.card { i // clauseTableColour clauseCount clauseWord h3 i = a } =
      Nat.card { i // countedWordPortColour clauseCount clauseWord i = a } :=
    Nat.card_congr (Equiv.subtypeEquiv (countedClausePortsEquiv clauseCount clauseWord h3)
      (by intro _; rfl))
  exact h.trans (countedWordPortColour_count clauseCount clauseWord a)

def varRowDegree (v : VariableRows varCount) : ℕ := (varWord v.1).1

def retainedTableColour (S : Finset (VariableRows varCount))
    (q : OrderedVariablePorts (retainedDegree S (varRowDegree varCount varWord))) : A :=
  countedWordPortColour varCount varWord (retainSockets S (varRowDegree varCount varWord) q)

omit [Fintype A] in
theorem retainedTableColour_count (S : Finset (VariableRows varCount))
    (hIso : ∀ v ∈ S, varRowDegree varCount varWord v = 0) (a : A) :
    Nat.card { j // retainedTableColour varCount varWord S j = a } =
      ∑ t, varCount t * finitePortCount (varWord t) a := by
  have h := retained_socketColour_count S (varRowDegree varCount varWord) hIso
    (countedWordPortColour varCount varWord) a
  exact h.trans (countedWordPortColour_count varCount varWord a)

omit [Fintype A] in
theorem fittedWordColours_balance (S : Finset (VariableRows varCount))
    (hIso : ∀ v ∈ S, varRowDegree varCount varWord v = 0)
    (hBal : ∀ a, (∑ t, clauseCount t * finitePortCount (clauseWord t) a) =
      ∑ t, varCount t * finitePortCount (varWord t) a) (a : A) :
    Nat.card { i // clauseTableColour clauseCount clauseWord h3 i = a } =
      Nat.card { j // retainedTableColour varCount varWord S j = a } := by
  rw [clauseTableColour_count,retainedTableColour_count _ _ _ hIso,hBal]

/-- Rounded row copies, their true occurrence colors, and isolate-only
density fit are sufficient to instantiate the original physical factory. -/
def fittedPaperFactoryOfIntegerWords {α : ℝ}
    [NeZero (integerMacroCount clauseCount)] (hα : 0 < α)
    (S : Finset (VariableRows varCount)) (hIso : ∀ v ∈ S, varRowDegree varCount varWord v = 0)
    (hBal : ∀ a, (∑ t, clauseCount t * finitePortCount (clauseWord t) a) =
      ∑ t, varCount t * finitePortCount (varWord t) a)
    (hfit : (Nat.card (RetainedRows S) : ℝ) * α ≤ integerMacroCount clauseCount)
    (sign : A → Bool) : PaperFactory α := by
  apply paperFactoryOfBalancedWords (retainedDegree S (varRowDegree varCount varWord)) hα
    (clauseTableColour clauseCount clauseWord h3) (retainedTableColour varCount varWord S) sign
    (fittedWordColours_balance clauseCount clauseWord h3 varCount varWord S hIso hBal)
  rwa [← Nat.card_eq_fintype_card]

end Response.SATModel.CensusReturn

#print axioms Response.SATModel.CensusReturn.fittedWordColours_balance
#print axioms Response.SATModel.CensusReturn.fittedPaperFactoryOfIntegerWords

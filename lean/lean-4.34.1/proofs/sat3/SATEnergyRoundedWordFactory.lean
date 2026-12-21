module

public import SATEnergyFittedIntegerFactory
@[expose] public section

/-! Wire the existing floor/ceiling/deficit arithmetic to the actual
finite PaperFactory. Each deficit is realized as a singleton row and the
density fit can delete only existing isolated variable rows. -/

noncomputable section
open scoped Classical BigOperators
open Finset Set Response.ER Response.SATGraph
namespace Response.SATModel.CensusReturn

open EnergyBridge

variable {A V C : Type} [Fintype A] [Fintype V] [Fintype C]

def roundedSingletonCounts (N : ℕ) (v : V → CountedReport A) (c : C → CountedReport A)
    (pv : V → ℝ) (pc : C → ℝ) : A → ℕ :=
  typedSingletonDeficit N pv pc (fun t a => finitePortCount (v t) a)
    (fun t a => finitePortCount (c t) a)

def positiveRoundedVariableCount (N : ℕ) (v : V → CountedReport A) (c : C → CountedReport A)
    (pv : V → ℝ) (pc : C → ℝ) : V ⊕ A → ℕ :=
  appendedSingletonCounts (typedFloor N pv) (roundedSingletonCounts N v c pv pc)

theorem roundedWordRates_balance
    (N : ℕ) (v : V → CountedReport A) (c : C → CountedReport A)
    (pv : V → ℝ) (pc : C → ℝ) (hv : ∀ t, 0 ≤ pv t) (hc : ∀ t, 0 ≤ pc t)
    (hReal : ∀ a, realLeftSlots pv (fun t a => finitePortCount (v t) a) a =
      realRightSlots pc (fun t a => finitePortCount (c t) a) a) (a : A) :
    (∑ t, typedCeil N pc t * finitePortCount (c t) a) =
      ∑ t, positiveRoundedVariableCount N v c pv pc t *
        finitePortCount (appendedSingletonRows v t) a := by
  rw [← countedWordPortColour_count (positiveRoundedVariableCount N v c pv pc)
    (appendedSingletonRows v) a]
  change _ = Nat.card {q : CountedWordPorts
    (appendedSingletonCounts (typedFloor N pv) (roundedSingletonCounts N v c pv pc))
    (appendedSingletonRows v) //
      countedWordPortColour (appendedSingletonCounts (typedFloor N pv)
        (roundedSingletonCounts N v c pv pc)) (appendedSingletonRows v) q = a}
  rw [appendedSingletonPorts_count]
  exact (typed_rounding_exact_sockets N pv pc (fun t a => finitePortCount (v t) a)
    (fun t a => finitePortCount (c t) a) hv hc hReal a).1.symm

/-- Actual factory construction for rounded finite measures. The isolate slack
is a real input, paid by existing degree-zero rows, not by adding name capacity. -/
def fittedPaperFactoryOfRoundedWords
    (N : ℕ) (v : V → CountedReport A) (c : C → CountedReport A)
    (pv : V → ℝ) (pc : C → ℝ) [NeZero (integerMacroCount (typedCeil N pc))]
    (hv : ∀ t, 0 ≤ pv t) (hc : ∀ t, 0 ≤ pc t) (h3 : ∀ t, (c t).1 = 3)
    (hReal : ∀ a, realLeftSlots pv (fun t a => finitePortCount (v t) a) a =
      realRightSlots pc (fun t a => finitePortCount (c t) a) a)
    {α : ℝ} (hα : 0 < α)
    (hIsoSlack :
      let p := Fintype.card (VariableRows (positiveRoundedVariableCount N v c pv pc))
      p - fittingPopulation α p (integerMacroCount (typedCeil N pc)) ≤
        (Finset.univ.filter (fun x =>
          varRowDegree (positiveRoundedVariableCount N v c pv pc) (appendedSingletonRows v) x = 0)).card)
    (sign : A → Bool) : PaperFactory α := by
  let D := varRowDegree (positiveRoundedVariableCount N v c pv pc) (appendedSingletonRows v)
  let p := Fintype.card (VariableRows (positiveRoundedVariableCount N v c pv pc))
  let m := integerMacroCount (typedCeil N pc)
  let P := exists_fitted_isolate_deletion D m α hIsoSlack
  let S := Classical.choose P
  have hS : (∀ x ∈ S, D x = 0) ∧ Nat.card (RetainedRows S) = fittingPopulation α p m :=
    Classical.choose_spec P
  have hfit : (Nat.card (RetainedRows S) : ℝ) * α ≤ m := by
    rw [hS.2]
    exact fittingPopulation_fitted hα p m
  exact fittedPaperFactoryOfIntegerWords (typedCeil N pc) c h3
    (positiveRoundedVariableCount N v c pv pc) (appendedSingletonRows v)
    hα S hS.1 (roundedWordRates_balance N v c pv pc hv hc hReal) hfit sign

end Response.SATModel.CensusReturn

#print axioms Response.SATModel.CensusReturn.roundedWordRates_balance
#print axioms Response.SATModel.CensusReturn.fittedPaperFactoryOfRoundedWords

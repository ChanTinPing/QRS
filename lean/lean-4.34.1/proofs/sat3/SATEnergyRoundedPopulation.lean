module

public import SATEnergyRoundedWordFactory
@[expose] public section

/-! Population and isolate asymptotics for the concrete rounded table.
These are about numbers of literal rows in that table; they do not
supply a probabilistic window estimate. -/

noncomputable section
open scoped Classical BigOperators Topology
open Finset Set Filter Response.SATGraph
namespace Response.SATModel.CensusReturn

open EnergyBridge

variable {A V C : Type} [Fintype A] [Fintype V] [Fintype C]

theorem integerMacroCount_eq (c : C → ℕ) : integerMacroCount c = ∑ t,c t := by
  unfold integerMacroCount ClauseRows CountedWordRows
  simp [Fintype.card_sigma]

theorem roundedVariableRows_eq (N : ℕ) (v : V → CountedReport A) (c : C → CountedReport A)
    (pv : V → ℝ) (pc : C → ℝ) :
    Fintype.card (VariableRows (positiveRoundedVariableCount N v c pv pc)) =
      roundedVariableTotal N pv pc (fun t a => finitePortCount (v t) a)
        (fun t a => finitePortCount (c t) a) := by
  change integerMacroCount (positiveRoundedVariableCount N v c pv pc) = _
  rw [integerMacroCount_eq,Fintype.sum_sum_type]
  rfl

private def rowPredicateEquiv {K : Type} (c : K → ℕ) (P : K → Prop) [DecidablePred P] :
    {w : CountedWordRows c // P w.1} ≃ (Σ k : {k // P k}, Fin (c k.val)) where
  toFun w := ⟨⟨w.val.1,w.property⟩,w.val.2⟩
  invFun k := ⟨⟨k.1.val,k.2⟩,k.1.property⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem countedWordRows_filtered {K : Type} [Fintype K] (c : K → ℕ) (P : K → Prop) :
    (Finset.univ.filter (fun w : CountedWordRows c => P w.1)).card =
      ∑ k ∈ Finset.univ.filter P, c k := by
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr (rowPredicateEquiv c P),Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact (Finset.sum_subtype _ (fun _ => by simp) _).symm

def roundedIsolateRows (N : ℕ) (v : V → CountedReport A) (pv : V → ℝ) : ℕ :=
  ∑ t ∈ Finset.univ.filter (fun t => (v t).1 = 0), typedFloor N pv t

theorem roundedIsolateRows_eq (N : ℕ) (v : V → CountedReport A) (c : C → CountedReport A)
    (pv : V → ℝ) (pc : C → ℝ) :
    (Finset.univ.filter (fun x => varRowDegree
      (positiveRoundedVariableCount N v c pv pc) (appendedSingletonRows v) x = 0)).card =
      roundedIsolateRows N v pv := by
  unfold roundedIsolateRows varRowDegree VariableRows CountedWordRows
  rw [Finset.card_filter,Finset.sum_filter,Fintype.sum_sigma,Fintype.sum_sum_type]
  simp [positiveRoundedVariableCount,appendedSingletonRows,appendedSingletonCounts,
    singletonPortWord]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : (v t).1 = 0
  · simp [h]
    change Fintype.card (Fin (typedFloor N pv t)) = typedFloor N pv t
    exact Fintype.card_fin _
  · simp [h]

theorem typed_population_limits
    (v : V → CountedReport A) (c : C → CountedReport A) (pv : V → ℝ) (pc : C → ℝ)
    (hv : ∀ t, 0 ≤ pv t) (hc : ∀ t, 0 ≤ pc t)
    (hReal : ∀ a, realLeftSlots pv (fun t a => finitePortCount (v t) a) a =
      realRightSlots pc (fun t a => finitePortCount (c t) a) a) :
    Tendsto (fun N : ℕ => (Fintype.card (VariableRows (positiveRoundedVariableCount N v c pv pc)) : ℝ) / N)
      atTop (𝓝 (∑ t,pv t)) ∧
    Tendsto (fun N : ℕ => (integerMacroCount (typedCeil N pc) : ℝ) / N) atTop (𝓝 (∑ t,pc t)) ∧
    Tendsto (fun N : ℕ => (roundedIsolateRows N v pv : ℝ) / N) atTop
      (𝓝 (∑ t ∈ Finset.univ.filter (fun t => (v t).1 = 0), pv t)) := by
  have hp := tendsto_finsetSum (Finset.univ : Finset V) (fun i _ => typed_floor_density pv i (hv i))
  have hc' := tendsto_finsetSum (Finset.univ : Finset C) (fun i _ => typed_ceil_density pc i (hc i))
  have hi := tendsto_finsetSum (Finset.univ.filter (fun t => (v t).1 = 0))
    (fun i _ => typed_floor_density pv i (hv i))
  refine ⟨?_,?_,?_⟩
  · simpa only [roundedVariableRows_eq,roundedVariableTotal,Nat.cast_add,Nat.cast_sum,
      add_div,Finset.sum_div,add_zero] using
      hp.add (typed_deficit_density pv pc (fun t a => finitePortCount (v t) a)
        (fun t a => finitePortCount (c t) a) hv hc hReal)
  · simpa only [integerMacroCount_eq,Nat.cast_sum,Finset.sum_div] using hc'
  · simpa only [roundedIsolateRows,Nat.cast_sum,Finset.sum_div] using hi

end Response.SATModel.CensusReturn

#print axioms Response.SATModel.CensusReturn.roundedIsolateRows_eq
#print axioms Response.SATModel.CensusReturn.typed_population_limits

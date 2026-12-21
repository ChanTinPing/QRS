module

public import BookPrivateCavitySameMStaticRowMaskAverage
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Pair of row rosters and exterior edge set code a graph with the two roots
labelled by Bool; for fixed root edge no distinct codes encode the same graph. -/
theorem pinnedTwoRow_code_injective (uv : Bool) :
    Function.Injective (fun z : RowState V×Finset (Sym2 V)=>
      pinnedTwoRowGraph z.2 z.1.1 z.1.2 uv) := by
  classical
  intro a b h
  apply Prod.ext
  · apply Prod.ext
    · ext x
      have he := congrFun (congrFun h (Sum.inl x)) (Sum.inr true)
      simpa [pinnedTwoRowGraph,rowChoice,decide_eq_decide] using he
    · ext x
      have he := congrFun (congrFun h (Sum.inl x)) (Sum.inr false)
      simpa [pinnedTwoRowGraph,rowChoice,decide_eq_decide] using he
  · ext e
    refine Sym2.inductionOn e (fun x y=> ?_)
    have he := congrFun (congrFun h (Sum.inl x)) (Sum.inl y)
    simpa [pinnedTwoRowGraph,decide_eq_decide] using he

/-- Refine the observation by a fixed row. Use the *exact* total budget rather than
allowing a truncated subtraction when the two row sizes exceed the budget. -/
noncomputable def exactObservedExterior (F R : Finset (Sym2 V)) (p : Finset V) (uv : Bool)
    (M : ℕ) (X : RowState V) : Finset (Finset (Sym2 V)) := by
  classical
  exact (F∪R).powerset.filter fun E=>
    F⊆E ∧ E.card+X.1.card+X.2.card=M ∧
    triangleFreeBool (pinnedTwoRowGraph E X.1 X.2 uv) ∧
    symmDiff (incidenceBoundary outsideEndpoints E) (symmDiff X.1 X.2)=p

omit [Fintype V] in
theorem exactObservedExterior_eq_rowCompletionRoster (F R : Finset (Sym2 V))
    (p : Finset V) (uv : Bool) (M : ℕ) (X : RowState V)
    (hBudget : X.1.card+X.2.card≤M) :
    exactObservedExterior F R p uv M X =
      rowCompletionRoster F R X.1 X.2 uv (outsideBudget M X) p := by
  classical
  ext E
  unfold exactObservedExterior rowCompletionRoster outsideBudget
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hE,hF,hM,hT,hP⟩
    exact ⟨hE,hF,by omega,hT,hP⟩
  · rintro ⟨hE,hF,hM,hT,hP⟩
    exact ⟨hE,hF,by omega,hT,hP⟩

noncomputable def cappedObservedCodes (F R : Finset (Sym2 V)) (p : Finset V) (uv : Bool)
    (M d parity : ℕ) : Finset (Σ _X : RowState V,Finset (Sym2 V)) :=
  (cappedRowStates F uv d parity).sigma (exactObservedExterior F R p uv M)

theorem cappedObservedCodes_row_sum (F R : Finset (Sym2 V)) (p : Finset V) (uv : Bool)
    (M d parity : ℕ) (hBudget : 2*d≤M) (pay : RowState V→ℝ) :
    (∑ z∈cappedObservedCodes F R p uv M d parity,pay z.1) =
      ∑ X∈cappedRowStates F uv d parity,rowWeight F R p uv M X*pay X := by
  classical
  unfold cappedObservedCodes
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro X hX
  have hh := (Finset.mem_filter.mp hX).2
  have hXBudget : X.1.card+X.2.card≤M := by omega
  rw [exactObservedExterior_eq_rowCompletionRoster F R p uv M X hXBudget]
  simp [rowWeight,nsmul_eq_mul]

end JSP960.BookPrivateCavity.SameM

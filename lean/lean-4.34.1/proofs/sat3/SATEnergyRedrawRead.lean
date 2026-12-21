module

public import SATEnergyRedrawGarden
@[expose] public section
noncomputable section
open scoped Classical
open Finset Response.ER Response.ER.Probe Response.SATGraph Response.SATGraph.Slate
namespace Response.SATModel.CensusReturn
variable {Y V : Type} [Fintype Y] [Fintype V] {u : ℕ} [NeZero u]
    (degree : V → ℕ) (l : Response.SATGraph.Ports u → Bool × Y)
    (r : OrderedVariablePorts degree → Bool × Y)
    (h : ∀ a, Nat.card {k // l k = a} = Nat.card {j // r j = a})
    (z : RedrawState degree r u)

omit [Fintype Y] in
theorem redraw_left (i : Fin u) (j : Fin 3) :
    ((redrawGarden degree l r h).left z (finProdFinEquiv (i,j))).val =
      l ((z (.inl i)).1 i,j) := by
  change l (finProdFinEquiv.symm
    (leftPerm degree r (z (leftOwner u V (finProdFinEquiv (i,j)))) (finProdFinEquiv (i,j)))) = _
  simp [leftPerm,leftOwner]

omit [Fintype Y] [NeZero u] in
theorem redraw_match (j : OrderedVariablePorts degree) :
    l (finProdFinEquiv.symm ((rightIndex degree l r h).symm j)) = r j := by
  have p := balancedSocketEquiv_color l r h ((balancedSocketEquiv l r h).symm j)
  rw [Equiv.apply_symm_apply] at p
  simp [rightIndex,p]

omit [Fintype Y] in
theorem redraw_right (v : V) (j : Fin (degree v)) :
    ((redrawGarden degree l r h).right z ((rightIndex degree l r h).symm ⟨v,j⟩)).val =
      r (variablePerm degree r (z (.inr v)).2 ⟨v,j⟩) := by
  let p : OrderedVariablePorts degree := ⟨v,j⟩
  let i := (rightIndex degree l r h).symm p
  change l (finProdFinEquiv.symm
    (rightPerm degree l r h (z (rightOwner degree l r h i)) i)) = _
  simp only [rightPerm,rightOwner,i,p,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact redraw_match degree l r h _

omit [Fintype Y] in
theorem redraw_right_sign (v : V) (j : Fin (degree v)) :
    ((redrawGarden degree l r h).right z ((rightIndex degree l r h).symm ⟨v,j⟩)).val.1 =
      (r ⟨v,j⟩).1 := by
  rw [redraw_right]
  let P := (z (.inr v)).2
  have he : ∀ {x y : Σ n : ℕ, Fin n → Bool} (hxy : x = y) (k : Fin y.1),
      x.2 (finCongr (congrArg Sigma.fst hxy).symm k) = y.2 k := by
    intro x y he k
    subst y
    rfl
  exact he (P.2 v) j

#print axioms redraw_left
#print axioms redraw_right
#print axioms redraw_right_sign
end Response.SATModel.CensusReturn

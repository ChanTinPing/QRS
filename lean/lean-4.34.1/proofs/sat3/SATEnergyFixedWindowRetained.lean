module

public import SATEnergyFixedWindowDraw
public import SATEnergyRoundedProjectedReadDraft
@[expose] public section

/-! Colour-conditioned reads in the actual fitted table. First select
a physical three-slot clause address of colour a, then follow its fixed
balance permutation to its retained variable. This transports the entire
word and distinguished position. In particular it is unaffected by the
arbitrary choice of which isolated rows to drop. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter Response.ER Finset Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open CensusReturn

theorem uniformDraw_equiv {I J X : Type} [Fintype I] [Fintype J]
    (pad : X) (e : I ≃ J) (f : J → AtWordPort X) :
    uniformDraw pad (fun i => f (e i)) = uniformDraw pad f := by
  by_cases hI : Nonempty I
  · have hJ : Nonempty J := Nonempty.map e hI
    rw [uniformDraw,dite_eq_left hI,uniformDraw,dite_eq_left hJ]
    unfold draw
    refine Fintype.sum_equiv e _ _ (fun i => ?_)
    simp only [Probe.uniform,Fintype.card_congr e]
  · have hJ : ¬ Nonempty J := fun h => hI (Nonempty.map e.symm h)
    simp only [uniformDraw,dite_eq_right hI,dite_eq_right hJ]

section
variable {A C V : Type} [Fintype C] [Fintype V]
variable (cc : C → ℕ) (cw : C → CountedReport A) (h3 : ∀ c, (cw c).1 = 3)
variable (vc : V → ℕ) (vw : V → CountedReport A)
variable (S : Finset (VariableRows vc)) (hIso : ∀ r ∈ S, varRowDegree vc vw r = 0)

abbrev physicalClauseFibre (a : A) :=
  {p : Ports (integerMacroCount cc) // clauseTableColour cc cw h3 p = a}

theorem clause_draw (pad a : A) :
    uniformDraw pad (fun q : physicalClauseFibre cc cw h3 a =>
      let t := countedClausePortsEquiv cc cw h3 q.val
      (⟨cw t.1.1, t.2⟩ : AtWordPort A)) =
    uniformDraw pad (fun t : {q : CountedWordPorts cc cw // countedWordPortColour cc cw q = a} =>
      (⟨cw t.val.1.1,t.val.2⟩ : AtWordPort A)) := by
  let e : physicalClauseFibre cc cw h3 a ≃
      {q : CountedWordPorts cc cw // countedWordPortColour cc cw q = a} :=
    Equiv.subtypeEquiv (countedClausePortsEquiv cc cw h3) (fun _ => Iff.rfl)
  exact uniformDraw_equiv pad e (fun t => ⟨cw t.val.1.1,t.val.2⟩)

include hIso in
theorem variable_draw (pad a : A)
    (h : ∀ x, Nat.card {k // clauseTableColour cc cw h3 k = x} =
      Nat.card {j // retainedTableColour vc vw S j = x}) :
    uniformDraw pad (fun q : physicalClauseFibre cc cw h3 a =>
      let t := balancedSocketEquiv (clauseTableColour cc cw h3) (retainedTableColour vc vw S) h q.val
      (⟨vw t.1.val.1,t.2⟩ : AtWordPort A)) =
    uniformDraw pad (fun t : {q : CountedWordPorts vc vw // countedWordPortColour vc vw q = a} =>
      (⟨vw t.val.1.1,t.val.2⟩ : AtWordPort A)) := by
  let e₁ : physicalClauseFibre cc cw h3 a ≃
      {q : OrderedVariablePorts (retainedDegree S (varRowDegree vc vw)) //
        retainedTableColour vc vw S q = a} :=
    Equiv.subtypeEquiv (balancedSocketEquiv (clauseTableColour cc cw h3)
      (retainedTableColour vc vw S) h)
      (fun x => by rw [balancedSocketEquiv_color (clauseTableColour cc cw h3) (retainedTableColour vc vw S) h x])
  let e := e₁.trans (retainedColourReadEquiv vc vw S hIso a)
  exact uniformDraw_equiv pad e (fun t => ⟨vw t.val.1.1,t.val.2⟩)
end

#print axioms clause_draw
#print axioms variable_draw
end Response.SATModel.EnergyBridge.WindowTrace

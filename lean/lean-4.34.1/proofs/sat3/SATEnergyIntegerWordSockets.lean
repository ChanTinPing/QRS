module

public import SATEnergyFiniteGardenTable
public import SATEnergyFiniteWordInventoryRound
@[expose] public section

/-! Turn rounded multiplicities into the literal finite words and sockets,
including one born row per counted singleton deficit. No substitute local
iid law is used to claim exact color counts. -/

noncomputable section
open scoped Classical BigOperators
open Finset Response.ER Response.SATGraph
namespace Response.SATModel.CensusReturn

open EnergyBridge

section IntegerMultiplicities

variable {A W : Type} [Fintype W]

abbrev CountedWordRows (c : W → ℕ) := Σ w : W, Fin (c w)

abbrev CountedWordPorts (c : W → ℕ) (w : W → CountedReport A) :=
  Σ v : CountedWordRows c, Fin (w v.1).1

def countedWordPortColour (c : W → ℕ) (w : W → CountedReport A) (q : CountedWordPorts c w) : A :=
  (w q.1.1).2 q.2

/-- Preserve the type, its exact repeated row, and the literal position
when exposing the finite fiber of a selected color. -/
def countedWordColourFibreEquiv (c : W → ℕ) (w : W → CountedReport A) (a : A) :
    {q : CountedWordPorts c w // countedWordPortColour c w q = a} ≃
      (Σ t : W, Fin (c t) × {i : Fin (w t).1 // (w t).2 i = a}) :=
  { toFun := fun q => ⟨q.val.1.1,q.val.1.2,⟨q.val.2,q.property⟩⟩
    invFun := fun z => ⟨⟨⟨z.1,z.2.1⟩,z.2.2.val⟩,z.2.2.property⟩
    left_inv := fun ⟨⟨⟨_,_⟩,_⟩,_⟩ => rfl
    right_inv := fun ⟨_,_,⟨_,_⟩⟩ => rfl }

/-- The measured integer count of each color is the number of literal addresses in its fiber. -/
theorem countedWordPortColour_count (c : W → ℕ) (w : W → CountedReport A) (a : A) :
    Nat.card {q : CountedWordPorts c w // countedWordPortColour c w q = a} =
      ∑ t, c t * finitePortCount (w t) a := by
  have h := Nat.card_congr (countedWordColourFibreEquiv c w a)
  conv_rhs at h =>
    rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
    simp only [Fintype.card_prod,Fintype.card_fin]
  rw [h]
  apply sum_congr rfl
  intro t _
  congr 1
  unfold finitePortCount
  rw [Fintype.card_subtype,Finset.card_filter]

/-- Clause words of length three may use the exact ordered slots of the
ordinary formula, without selecting a clause position again. -/
def countedClausePortsEquiv (c : W → ℕ) (w : W → CountedReport A)
    (h3 : ∀ t, (w t).1 = 3) :
    Ports (Fintype.card (CountedWordRows c)) ≃ CountedWordPorts c w :=
  ((Equiv.prodCongr (Fintype.equivFin (CountedWordRows c)).symm (Equiv.refl _))).trans
    ((Equiv.sigmaEquivProd _ _).symm.trans (Equiv.sigmaCongrRight (fun v => finCongr (h3 v.1).symm)))

end IntegerMultiplicities

variable {A W : Type} [Fintype A] [Fintype W]

def appendedSingletonRows (v : W → CountedReport A) : W ⊕ A → CountedReport A :=
  Sum.elim v singletonPortWord

def appendedSingletonCounts (c : W → ℕ) (d : A → ℕ) : W ⊕ A → ℕ :=
  Sum.elim c d

/-- The surplus is paid by real one-port rows, not by changing colors
of existing sockets. -/
theorem appendedSingletonPorts_count (c : W → ℕ) (d : A → ℕ)
    (v : W → CountedReport A) (a : A) :
    Nat.card {q : CountedWordPorts (appendedSingletonCounts c d) (appendedSingletonRows v) //
      countedWordPortColour (appendedSingletonCounts c d) (appendedSingletonRows v) q = a} =
      (∑ t, c t * finitePortCount (v t) a) + d a := by
  rw [countedWordPortColour_count, Fintype.sum_sum_type]
  simp only [appendedSingletonCounts,appendedSingletonRows,Sum.elim_inl,Sum.elim_inr]
  congr 1
  have h (b : A) : finitePortCount (singletonPortWord b) a = if b = a then 1 else 0 := by
    unfold finitePortCount singletonPortWord
    split_ifs <;> simp
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Response.SATModel.CensusReturn

#print axioms Response.SATModel.CensusReturn.countedWordPortColour_count
#print axioms Response.SATModel.CensusReturn.appendedSingletonPorts_count
#print axioms Response.SATModel.CensusReturn.countedClausePortsEquiv

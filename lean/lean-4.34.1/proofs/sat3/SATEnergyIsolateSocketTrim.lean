module

public import SATEnergyIntegerWordSockets
public import SATEnergyInventoryIsolateSlack
@[expose] public section

/-! Fitting the variable population deletes only certified degree-zero rows.
This supplies the missing deterministic proof that the rounded occurrence
inventory and its colors are unchanged. -/

noncomputable section
open scoped Classical BigOperators
open Finset Set Response.ER Response.SATGraph
namespace Response.SATModel.CensusReturn

open EnergyBridge

variable {V : Type} [Fintype V]

abbrev RetainedRows (S : Finset V) := {v : V // v ∉ S}

def retainedDegree (S : Finset V) (d : V → ℕ) (x : RetainedRows S) := d x.val

def retainSockets (S : Finset V) (d : V → ℕ) :
    OrderedVariablePorts (retainedDegree S d) → OrderedVariablePorts d :=
  fun q => ⟨q.1.val,q.2⟩

omit [Fintype V] in
theorem retainSockets_bijective (S : Finset V) (d : V → ℕ)
    (hisol : ∀ x ∈ S, d x = 0) : Function.Bijective (retainSockets S d) := by
  constructor
  · intro a b h
    rcases a with ⟨⟨a,ha⟩,i⟩
    rcases b with ⟨⟨b,hb⟩,j⟩
    have hv : a = b := congrArg Sigma.fst h
    subst b
    have hij : i = j := by
      cases h
      rfl
    subst j
    rfl
  · rintro ⟨v,i⟩
    have hv : v ∉ S := fun hs => by
      have hzero := hisol v hs
      exact (Nat.not_lt_zero _) (i.isLt.trans_eq hzero)
    exact ⟨⟨⟨v,hv⟩,i⟩,rfl⟩

/-- The actual socket inventory is identical after dropping isolated rows. -/
def retainSocketsEquiv (S : Finset V) (d : V → ℕ) (hisol : ∀ x ∈ S, d x = 0) :
    OrderedVariablePorts (retainedDegree S d) ≃ OrderedVariablePorts d :=
  Equiv.ofBijective (retainSockets S d) (retainSockets_bijective S d hisol)

omit [Fintype V] in
theorem retained_socketColour_count {A : Type} (S : Finset V) (d : V → ℕ)
    (hisol : ∀ x ∈ S, d x = 0) (f : OrderedVariablePorts d → A) (a : A) :
    Nat.card {q // f (retainSockets S d q) = a} = Nat.card {q // f q = a} := by
  exact Nat.card_congr (Equiv.subtypeEquiv (retainSocketsEquiv S d hisol) (by intro _; rfl))

theorem retainedRows_card (S : Finset V) :
    Fintype.card (RetainedRows S) = Fintype.card V - S.card := by
  rw [Fintype.card_subtype_compl]
  simp

theorem exists_fitted_isolate_deletion (d : V → ℕ) (m : ℕ) (α : ℝ)
    (havail : Fintype.card V - fittingPopulation α (Fintype.card V) m ≤
      (Finset.univ.filter (fun x => d x = 0)).card) :
    ∃ S : Finset V, (∀ x ∈ S, d x = 0) ∧
      Nat.card (RetainedRows S) = fittingPopulation α (Fintype.card V) m := by
  obtain ⟨S, hsub, hcard⟩ := Finset.exists_subset_card_eq havail
  refine ⟨S,fun x hx => (Finset.mem_filter.mp (hsub hx)).2,?_⟩
  rw [Nat.card_eq_fintype_card, retainedRows_card, hcard, Nat.sub_sub_self (fittingPopulation_le _ _ _)]

end Response.SATModel.CensusReturn

#print axioms Response.SATModel.CensusReturn.retainSocketsEquiv
#print axioms Response.SATModel.CensusReturn.exists_fitted_isolate_deletion

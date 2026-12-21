module

public import ZigzagMenuLong
public import ZigzagProfileFund
public import ZigzagRepairNextConditional
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue Slots
variable {n b k : ℕ} {u B : ℕ → ℕ}

open Witness
def Qualified (G : Graph n) (b : ℕ) (ε : ℝ) :=
  ∀ {I : Type} [Fintype I] {room : Block n → Prop} {K g m x t f : ℕ} {D R δ : ℝ}
    (a : I → Trial G b K room) (c : I → ℝ),
    (∀ i, 0 ≤ c i) → (∑ i, c i) = 1 →
    Geometry n (b-1) g m D → SlotScale (b-1) m D → Witness.Wide (b-1:ℕ) x →
    (∀ i, Shape (a i).P (b-1) g) →
    (∀ i, Witness.Profile (a i).P (b-1) false) →
    (∀ i j u, (classes (a i).P u).card = (classes (a j).P u).card) →
    (x:ℝ)/(16*(↑(b-1):ℝ)) + 2*D^5*(↑(b-1):ℝ) ≤ level x (b-1) →
    (∀ i, OnResidue (a i).P (a i).V x (b-1) t f) →
    Replica.Profile.admissible n b x t →
    (∀ i, nearby (a i).V (fun j => (a j).V) c ≤ R) →
    (∀ i, Paid (a i).P (b-1) D R δ) →
    ConditionalBudget G b K (2*(8/D+ε)+(ε+δ))

end Response.Zigzag.Replica.FibreRepair.Transition

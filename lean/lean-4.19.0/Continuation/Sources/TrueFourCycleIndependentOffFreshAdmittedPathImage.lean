module

public import TrueFourCycleIndependentOffFreshTwoRealArmsSameAtlas
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Count the image of the admitted typed path/tip constructor in
the literal marked roster. Periodic labels are not quotient clocks:
the encoding records both actual native words and their terminal
offer. Surjectivity onto a larger roster is not presumed. -/
theorem off_fresh_admitted_path_tip_image_card {X Y : Type*}
    (N d l r k : ℕ) (G : Graph)
    (paths : Finset X) (tips : X→Finset Y)
    (encode : OffFreshPathTip X Y paths tips → DegreeGateHostMarkedObject)
    (hInj : Function.Injective encode)
    (hAdmit : ∀ x,encode x∈offFreshNativeMarkedSector N d l r k G) :
    let Im := Finset.univ.image encode
    Im⊆offFreshNativeMarkedSector N d l r k G ∧
      (Im.card:ℝ)=∑ p∈paths,((tips p).card:ℝ) := by
  intro Im
  constructor
  · intro x hx
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    exact hAdmit p
  · have hEq : Im.card = Fintype.card (OffFreshPathTip X Y paths tips) := by
      change (Finset.univ.image encode).card=_
      rw [Finset.card_image_of_injective _ hInj,Finset.card_univ]
    rw [Fintype.card_sigma] at hEq
    simp only [Fintype.card_coe] at hEq
    rw [Finset.univ_eq_attach] at hEq
    have H : Im.card=∑ p∈paths,(tips p).card := by
      rw [hEq]
      exact Finset.sum_attach paths (fun p=>(tips p).card)
    exact_mod_cast H

/-- Exhaustion is precisely the reverse implication in the
physical classifier. If given, the counted image is the original
cell, not a proxy with an accidentally different boundary. -/
theorem off_fresh_literal_cell_eq_admitted_path_tip_image {X Y : Type*}
    (cell : Finset DegreeGateHostMarkedObject) (paths : Finset X) (tips : X→Finset Y)
    (encode : OffFreshPathTip X Y paths tips → DegreeGateHostMarkedObject)
    (hAdmit : ∀ x,encode x∈cell)
    (hExhaust : ∀ z∈cell, ∃ x,encode x=z) :
    cell=Finset.univ.image encode := by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx⟩ := hExhaust z hz
    exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,hx⟩
  · intro hz
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    exact hAdmit x

#print axioms off_fresh_admitted_path_tip_image_card
#print axioms off_fresh_literal_cell_eq_admitted_path_tip_image
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

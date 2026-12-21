module

public import TrueFourCycleIndependentOffNativePhysicalCoverage
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical
noncomputable section

/-- The two repeated cases have a true physical pin budget, not
just formal disjointness.  The common actual edge is the image of
each exposing pair, so the same two-element set covers both. -/
theorem off_native_equal_actual_repeat_floor
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (t u : Offer) (ht : t∈C.roster) (hu : u∈C.roster) :
    let e := degreeGateBirthParent t
    let f := degreeGateBirthParent u
    let L := degreeGateAncestralBirths C hs e (C.live t ht).1
    let R := degreeGateAncestralBirths C hs f (C.live u hu).1
    let U := degreeGateEdgeVertices (degreeGatePositiveSupport (L.toFinset∪R.toFinset))
    let A := offExposeEndpoints e
    let B := offExposeEndpoints f
    A.image C.φ = B.image C.φ →
    (Disjoint A B → 2≤U.card-(U.image C.φ).card) ∧
      ((A∪B).card=3 → 1≤U.card-(U.image C.φ).card) := by
  intro e f L R U A B hEq
  have hU : A∪B⊆U := off_native_exposed_inside_positive_support C hs t u ht hu
  have hA : A.card=2 := off_native_birth_parent_card t
  have hB : B.card=2 := off_native_birth_parent_card u
  have hCover : (A∪B).image C.φ ⊆ A.image C.φ := by
    rw [Finset.image_union,←hEq,Finset.union_idempotent]
  have hTwo : (A.image C.φ).card≤2 := Finset.card_image_le.trans_eq hA
  have hImg (s : Finset ℕ) :
      @Finset.image ℕ ℕ (fun a b => Classical.propDecidable (a = b)) C.φ s = s.image C.φ := by
    congr 1
    exact Subsingleton.elim _ _
  rw [← hImg (A ∪ B)] at hCover
  rw [← hImg U]
  refine ⟨?_,?_⟩
  · intro hDisj
    have hFour : (A∪B).card=4 := by rw [Finset.card_union_of_disjoint hDisj,hA,hB]
    exact off_exposing_force_equal_disjoint_two C.φ _ _ _ hU hFour hCover hTwo
  · intro hThree
    exact off_exposing_force_equal_shared_one C.φ _ _ _ hU hThree hCover hTwo

#print axioms off_native_equal_actual_repeat_floor
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

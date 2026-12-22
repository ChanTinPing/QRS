module

public import TrueFourCycleIndependentOffShortActualRelativeAtoms
public import TrueFourCycleIndependentOffFreshPositiveAncestorBirth
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Forward half of the literal ancestor/address correspondence. A
synthetic ancestor lies in the raw strict cone, even if different
synthetic marks happen to share the same physical clock. -/
theorem off_short_ancestral_birth_is_strict_cone
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (e : Edge) (he : e∈C.graph) (t : Offer) (ht : t∈C.roster)
    (hA : t∈degreeGateAncestralBirths C hs e he) :
    DegreeGateStrictCone (degreeGateOfferAddress C hs t ht)
      (degreeGateResourceAddress C hs e he) := by
  generalize hk : e.2=k
  induction k using Nat.strong_induction_on generalizing e with
  | ind k ih =>
    by_cases hR : e=(0,1)
    · subst e
      simp [degreeGateAncestralBirths] at hA
    · let w := degreeGateBirthOf hs e he hR
      have hw := degree_gate_birth_of_spec hs e he hR
      let p := degreeGateBirthParent w
      have hp := degree_gate_tree_parent_decreases C e w hw.1 hw.2
      rw [degreeGateAncestralBirths,dite_eq_right hR] at hA
      rw [degree_gate_resource_address_step C hs e he hR]
      rcases List.mem_append.mp hA with hOld|hLast
      · obtain ⟨g,L,hL⟩ := ih p.2 (hp.2.trans_le hk.le) p hp.1 hOld rfl
        refine ⟨g,L++[(C.physical w,degreeGatePaintEdge C.φ e)],?_⟩
        rw [←List.append_assoc,hL]
      · have htW : t=w := by simpa using hLast
        subst t
        refine ⟨degreeGatePaintEdge C.φ e,[],?_⟩
        simp [degreeGateOfferAddress,w]

/-- The raw clock-cone exclusion supplied by the actual ordered
window is strong enough for the typed fork test of 9b1ccb48. -/
theorem off_short_raw_nonnested_implies_typed
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (t u : Offer) (ht : t∈C.roster) (hu : u∈C.roster)
    (hN : ¬DegreeGateClockCone (degreeGateOfferAddress C hs t ht) (degreeGateOfferAddress C hs u hu) ∧
      ¬DegreeGateClockCone (degreeGateOfferAddress C hs u hu) (degreeGateOfferAddress C hs t ht)) :
    offNativeNested C hs t u ht hu=false := by
  apply (off_native_fork_not_nested C hs t u ht hu).mpr
  constructor
  · intro h
    exact hN.1 (Or.inr (off_short_ancestral_birth_is_strict_cone C hs
      (degreeGateBirthParent u) (C.live u hu).1 t ht h))
  · intro h
    exact hN.2 (Or.inr (off_short_ancestral_birth_is_strict_cone C hs
      (degreeGateBirthParent t) (C.live t ht).1 u hu h))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

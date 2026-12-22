module

public import TrueFourCycleIndependentOffShortSoleAliasAtlasAddressSuffix
public import TrueFourCycleIndependentOffShortRawConeTyped
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- An actual formal endpoint is initial or has an actual birth on
its own canonical ancestor path. -/
theorem off_short_actual_endpoint_birth_on_spine
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (e : Edge) (he : e∈C.graph) (x : ℕ) (hx : x∈({e.1,e.2}:Finset ℕ)) :
    x≤1 ∨ ∃ t∈degreeGateAncestralBirths C hs e he,t.c=x := by
  generalize hK : e.2=k
  induction k using Nat.strong_induction_on generalizing e with
  | ind k ih =>
    by_cases hR : e=(0,1)
    · subst e
      refine Or.inl ?_
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      omega
    · let t := degreeGateBirthOf hs e he hR
      have ht := degree_gate_birth_of_spec hs e he hR
      let p := degreeGateBirthParent t
      have hp := degree_gate_tree_parent_decreases C e t ht.1 ht.2
      by_cases hTop : t.c=x
      · refine Or.inr ⟨t,?_,hTop⟩
        rw [degreeGateAncestralBirths,dite_eq_right hR]
        simp [t]
      · have hpx : x∈({p.1,p.2}:Finset ℕ) := by
          obtain h|h := ht.2
          · rw [h] at hx
            simp only [Finset.mem_insert,Finset.mem_singleton] at hx
            rcases hx with hx|hx
            · simp [p,t,degreeGateBirthParent,hx]
            · exact (hTop hx.symm).elim
          · rw [h] at hx
            simp only [Finset.mem_insert,Finset.mem_singleton] at hx
            rcases hx with hx|hx
            · simp [p,t,degreeGateBirthParent,hx]
            · exact (hTop hx.symm).elim
        rcases ih p.2 (hp.2.trans_le hK.le) p hp.1 hpx rfl with h|⟨u,hu,hx⟩
        · exact Or.inl h
        · refine Or.inr ⟨u,?_,hx⟩
          rw [degreeGateAncestralBirths,dite_eq_right hR]
          exact List.mem_append_left _ hu

/-- Shared formal ancestry implies one literal shared raw index
in the same atlas. The physical equality of paint labels is not
used to declare any common ancestor. -/
theorem off_short_actual_common_formal_birth_shared_index
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (e f : Edge) (he : e∈C.graph) (hf : f∈C.graph)
    (t : Offer) (ht : t∈C.roster)
    (hL : t∈degreeGateAncestralBirths C hs e he)
    (hR : t∈degreeGateAncestralBirths C hs f hf) :
    ∃ i,DegreeGateSharedIndex (degreeGateResourceAddress C hs e he)
      (degreeGateResourceAddress C hs f hf) i ∧
      (degreeGateOfferAddress C hs t ht).1.length=i := by
  let X := degreeGateResourceAddress C hs e he
  let Y := degreeGateResourceAddress C hs f hf
  let τ := degreeGateOfferAddress C hs t ht
  obtain ⟨i,hi⟩ := (degree_gate_ancestor_at_all X τ).mp
    (off_short_ancestral_birth_is_strict_cone C hs e he t ht hL)
  obtain ⟨j,hj⟩ := (degree_gate_ancestor_at_all Y τ).mp
    (off_short_ancestral_birth_is_strict_cone C hs f hf t ht hR)
  have h := hi.trans hj.symm
  have hEq := (degree_gate_common_ancestor_indices X Y i j h).1
  refine ⟨i.val,?_,?_⟩
  · unfold DegreeGateSharedIndex
    have hjLt : i.val < Y.length := hEq.symm ▸ j.isLt
    refine ⟨i.isLt,hjLt,?_⟩
    have hIndex : (⟨i.val,hjLt⟩ : Fin Y.length) = j := Fin.ext hEq
    exact h.trans (congrArg (degreeGateAncestorAt Y) hIndex).symm
  · change τ.1.length = i.val
    exact (congrArg (fun q : DegreeGateWordOffer => q.1.length) hi.symm).trans
      (degree_gate_ancestor_at_length X i)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

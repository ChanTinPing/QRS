module

public import TrueFourCycleIndependentOffFreshLiftVisitedChild
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- A strict ancestor of a word ending in one last selected birth is
either a strict ancestor of its parent word or that very last birth
at the parent. No sibling can become a new positive ancestor. -/
theorem off_fresh_strict_cone_snoc
    (A : DegreeGateWord) (t : Offer) (y : Edge) (q : DegreeGateWordOffer)
    (h : DegreeGateStrictCone q (A++[(t,y)])) :
    DegreeGateStrictCone q A ∨ q=(A,t) := by
  induction A generalizing q with
  | nil =>
    obtain ⟨W,u⟩ := q
    obtain ⟨v,Z,hZ⟩ := h
    have hN := congrArg List.length hZ
    simp only [List.length_append,List.length_singleton,List.length_nil] at hN
    have hW : W=[] := List.length_eq_zero_iff.mp (by omega)
    have hZ' : Z=[] := List.length_eq_zero_iff.mp (by omega)
    subst W
    subst Z
    change [(u,v)]=[(t,y)] at hZ
    exact Or.inr (Prod.ext rfl (congrArg Prod.fst (List.cons.inj hZ).1))
  | cons x A ih =>
    obtain ⟨W,u⟩ := q
    obtain ⟨v,Z,hZ⟩ := h
    cases W with
    | nil =>
      change (u,v)::Z=x::(A++[(t,y)]) at hZ
      exact Or.inl ⟨v,A,congrArg (fun z=>z::A) (List.cons.inj hZ).1⟩
    | cons w W =>
      change w::((W++[(u,v)])++Z)=x::(A++[(t,y)]) at hZ
      obtain ⟨hw,hTail⟩ := List.cons.inj hZ
      subst w
      rcases ih (W,u) ⟨v,Z,hTail⟩ with he|he
      · obtain ⟨v',Z',hZ'⟩ := he
        exact Or.inl ⟨v',Z',congrArg (List.cons x) hZ'⟩
      · have hsnd := congrArg Prod.snd he
        exact Or.inr (Prod.ext (congrArg (List.cons x) (congrArg Prod.fst he)) hsnd)

/-- Every strict positive ancestor of the selected resource address
is an actual synthetic birth, not a relabelled or merely permitted
candidate. Its physical type and exact parent address are retained. -/
theorem off_fresh_positive_ancestor_has_synthetic_birth
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (e : Edge) (he : e∈S.graph) (q : DegreeGateWordOffer)
    (hq : DegreeGateStrictCone q (degreeGateResourceAddress S hs e he)) :
    ∃ t : Offer,∃ ht : t∈S.roster,
      S.physical t=q.2 ∧
      degreeGateResourceAddress S hs (degreeGateBirthParent t) (S.live t ht).1=q.1 ∧
      t∈degreeGateAncestralBirths S hs e he := by
  generalize hk : e.2=k
  induction k using Nat.strong_induction_on generalizing e with
  | ind k ih =>
    by_cases hRoot : e=(0,1)
    · subst e
      rw [degree_gate_resource_address_root] at hq
      obtain ⟨r,L,hL⟩ := hq
      have hLen := congrArg List.length hL
      simp at hLen
    · let t := degreeGateBirthOf hs e he hRoot
      have ht := degree_gate_birth_of_spec hs e he hRoot
      let p := degreeGateBirthParent t
      have hp := degree_gate_tree_parent_decreases S e t ht.1 ht.2
      rw [degree_gate_resource_address_step S hs e he hRoot] at hq
      rcases off_fresh_strict_cone_snoc _ _ _ _ hq with hP|hLast
      · obtain ⟨u,hu,hU,hA,hB⟩ := ih p.2 (hp.2.trans_le hk.le) p hp.1 hP rfl
        exact ⟨u,hu,hU,hA,by
          rw [degreeGateAncestralBirths,dite_eq_right hRoot]
          exact List.mem_append_left _ hB⟩
      · exact ⟨t,ht.1,(congrArg Prod.snd hLast).symm,(congrArg Prod.fst hLast).symm,by
          rw [degreeGateAncestralBirths,dite_eq_right hRoot]
          exact List.mem_append_right _ (by simp [t])⟩

#print axioms off_fresh_positive_ancestor_has_synthetic_birth
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

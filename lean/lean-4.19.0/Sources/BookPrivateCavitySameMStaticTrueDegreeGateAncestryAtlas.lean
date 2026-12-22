module

public import BookPrivateCavitySameMStaticTrueDegreeGateRawFork
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_strict_cone_snoc (A : DegreeGateWord) (t : Offer) (r : Edge)
    (q : DegreeGateWordOffer) :
    DegreeGateStrictCone q (A++[(t,r)]) ↔ DegreeGateStrictCone q A ∨ q=(A,t) := by
  constructor
  · rintro ⟨y,hy⟩
    have hLen := List.IsPrefix.length_le hy
    by_cases h : (q.1++[(q.2,y)]).length≤A.length
    · exact Or.inl ⟨y,List.prefix_of_prefix_length_le hy (List.prefix_append _ _) h⟩
    · have hEqLen : (q.1++[(q.2,y)]).length=(A++[(t,r)]).length := by simp at h hLen ⊢; omega
      have he := hy.eq_of_length hEqLen
      have hLen' : q.1.length=A.length := by simp at hEqLen; omega
      obtain ⟨hL,hR⟩ := List.append_inj he hLen'
      exact Or.inr (Prod.ext hL (congrArg Prod.fst (List.cons.inj hR).1))
  · rintro (⟨y,hy⟩|rfl)
    · exact ⟨y,hy.trans (List.prefix_append _ _)⟩
    · exact ⟨r,by simp⟩

theorem degree_gate_ancestral_code_atlas (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (e : Edge) (he : e∈s.graph) (q : DegreeGateWordOffer) :
    q∈(degreeGateAncestralBirths s hs e he).toFinset.image (degreeGateCandidateCode s hs) ↔
      DegreeGateStrictCone q (degreeGateResourceAddress s hs e he) := by
  generalize hk : e.2=k
  induction k using Nat.strong_induction_on generalizing e with
  | ind k ih =>
    by_cases h : e=(0,1)
    · subst e
      rw [degreeGateAncestralBirths,dite_eq_left rfl,degree_gate_resource_address_root]
      simp only [List.toFinset_nil,image_empty,Finset.notMem_empty,false_iff]
      rintro ⟨y,L,he⟩
      have he := congrArg List.length he
      simp at he
    · let t := degreeGateBirthOf hs e he h
      have ht := degree_gate_birth_of_spec hs e he h
      let p := degreeGateBirthParent t
      have hp := degree_gate_tree_parent_decreases s e t ht.1 ht.2
      have hpk : p.2<k := hp.2.trans_le hk.le
      have hI := ih p.2 hpk p hp.1 rfl
      rw [degree_gate_resource_address_step s hs e he h,degreeGateAncestralBirths,dite_eq_right h]
      change q∈(degreeGateAncestralBirths s hs p hp.1++[t]).toFinset.image (degreeGateCandidateCode s hs) ↔
        DegreeGateStrictCone q (degreeGateResourceAddress s hs p hp.1++[(s.physical t,degreeGatePaintEdge s.φ e)])
      rw [degree_gate_strict_cone_snoc]
      have hCode : degreeGateCandidateCode s hs t=(degreeGateResourceAddress s hs p hp.1,s.physical t) := by
        rw [degreeGateCandidateCode,dite_eq_left ht.1]
        rfl
      rw [←hCode,←hI,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,insert_empty_eq,Finset.image_union,Finset.image_singleton,
        Finset.mem_union,Finset.mem_singleton]

theorem degree_gate_pair_ancestry_roster_exact (u v : ℕ) (s₀ : Offer)
    (T : Finset Offer) (d : ℕ) :
    let s := degreeGateLayers T (degreeGateCoverStart u v s₀) d
    let hs := degree_gate_tree_layers T _ (degree_gate_tree_start u v s₀) d
    let E := degreeGateNativeAtlas u v s₀ T d
    ∀ m n : ↥s.roster,
    let X := (degreeGateAncestralBirths s hs (degreeGateBirthParent m.1) (s.live m.1 m.2).1).toFinset ∪
      (degreeGateAncestralBirths s hs (degreeGateBirthParent n.1) (s.live n.1 n.2).1).toFinset
    X.image (degreeGateCandidateCode s hs) =
      degreeGatePositiveSelected (degreeGateDirectRoster T d (canonicalEdge u v) none) (E m).1 (E n).1 := by
  intro s hs E m n X
  ext q
  have hM := degree_gate_ancestral_code_atlas s hs (degreeGateBirthParent m.1) (s.live m.1 m.2).1 q
  have hN := degree_gate_ancestral_code_atlas s hs (degreeGateBirthParent n.1) (s.live n.1 n.2).1 q
  have hEM : (E m).1.1=degreeGateResourceAddress s hs (degreeGateBirthParent m.1) (s.live m.1 m.2).1 := by
    change (degreeGateCandidateCode s hs m.1).1=_
    rw [degreeGateCandidateCode,dite_eq_left m.2]
    rfl
  have hEN : (E n).1.1=degreeGateResourceAddress s hs (degreeGateBirthParent n.1) (s.live n.1 n.2).1 := by
    change (degreeGateCandidateCode s hs n.1).1=_
    rw [degreeGateCandidateCode,dite_eq_left n.2]
    rfl
  rw [Finset.image_union,Finset.mem_union,hM,hN,←hEM,←hEN]
  constructor
  · intro h
    apply mem_filter.mpr
    refine ⟨?_,h⟩
    rcases h with h|h
    · exact degree_gate_roster_ancestral T d (canonicalEdge u v) none (E m).1 q (E m).2 h
    · exact degree_gate_roster_ancestral T d (canonicalEdge u v) none (E n).1 q (E n).2 h
  · intro h
    exact (mem_filter.mp h).2

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import BookPrivateCavitySameMStaticTrueDegreeGateFirstRepeat
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.BookJointSurvival
open scoped Classical
noncomputable section

theorem degree_gate_incidence_labels_distinct (s : DegreeGateCoverChart) (t : Offer)
    (ht : t∈s.roster) (q : Edge) (hq : q∈t.edges) : s.φ q.1≠s.φ q.2 := by
  intro he
  have hP := mem_image_of_mem (degreeGatePaintEdge s.φ) (List.mem_toFinset.mpr hq)
  rw [s.label t ht] at hP
  have hNo : (degreeGatePaintEdge s.φ q).1<(degreeGatePaintEdge s.φ q).2 := by
    have H := List.mem_toFinset.mp hP
    simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at H
    rcases H with h|h|h <;> rw [h]
    · exact (s.physical t).ab
    · exact (s.physical t).bc
    · exact (s.physical t).ab.trans (s.physical t).bc
  simp [degreeGatePaintEdge,canonicalEdge,he] at hNo

theorem degree_gate_same_focus_same_birth_label (s : DegreeGateCoverChart) (t u : Offer)
    (ht : t∈s.roster) (hu : u∈s.roster)
    (hPar : degreeGateBirthParent t=degreeGateBirthParent u)
    (hTop : s.φ t.c=s.φ u.c) :
    t=u := by
  let f := degreeGatePaintEdge s.φ
  have ha : t.a=u.a := congrArg Prod.fst hPar
  have hEdge1 : f (degreeGateBirthParent t)∈(s.physical t).edges := by
    apply List.mem_toFinset.mp
    rw [←s.label t ht]
    exact mem_image_of_mem _ (by simp [Offer.edges,degreeGateBirthParent])
  have hEdge2 : f (t.a,t.c)∈(s.physical t).edges := by
    apply List.mem_toFinset.mp
    rw [←s.label t ht]
    exact mem_image_of_mem _ (by simp [Offer.edges])
  have hEdge3 : f (degreeGateBirthParent t)∈(s.physical u).edges := by
    rw [hPar]
    apply List.mem_toFinset.mp
    rw [←s.label u hu]
    exact mem_image_of_mem _ (by simp [Offer.edges,degreeGateBirthParent])
  have hEq : f (t.a,t.c)=f (u.a,u.c) := by
    change canonicalEdge (s.φ t.a) (s.φ t.c)=canonicalEdge (s.φ u.a) (s.φ u.c)
    rw [ha,hTop]
  have hEdge4 : f (t.a,t.c)∈(s.physical u).edges := by
    rw [hEq]
    apply List.mem_toFinset.mp
    rw [←s.label u hu]
    exact mem_image_of_mem _ (by simp [Offer.edges])
  have hNe : f (degreeGateBirthParent t)≠f (t.a,t.c) := by
    intro h
    have h0 : s.φ t.b≠s.φ t.c :=
      degree_gate_incidence_labels_distinct s t ht (t.b,t.c) (by simp [Offer.edges])
    have h1 : s.φ t.a≠s.φ t.c :=
      degree_gate_incidence_labels_distinct s t ht (t.a,t.c) (by simp [Offer.edges])
    change canonicalEdge (s.φ t.a) (s.φ t.b)=canonicalEdge (s.φ t.a) (s.φ t.c) at h
    rcases degree_gate_canonical_pair_cases _ _ _ _ h with ⟨_,h⟩|⟨h,_⟩
    · exact h0 h
    · exact h1 h
  have hPhys := offer_eq_of_two_edges hNe hEdge1 hEdge2 hEdge3 hEdge4
  exact s.localUnique t ht u hu hPhys ⟨degreeGateBirthParent t,by simp [Offer.edges,degreeGateBirthParent],
    by rw [hPar]; simp [Offer.edges,degreeGateBirthParent]⟩

/-- An old physical birth label cannot cost a full codegree row: after
the parent and the set of previously assigned labels are fixed, there
are at most that many actual candidate occurrences. -/
theorem degree_gate_repeated_birth_card (s : DegreeGateCoverChart) (e : Edge) (V : Finset ℕ) :
    (s.roster.filter fun t=>degreeGateBirthParent t=e ∧ s.φ t.c∈V).card≤V.card := by
  apply Finset.card_le_card_of_injOn (fun t=>s.φ t.c)
  · exact fun t ht=>(mem_filter.mp ht).2.2
  · intro t ht u hu he
    obtain ⟨ht0,ht1,_⟩ := mem_filter.mp ht
    obtain ⟨hu0,hu1,_⟩ := mem_filter.mp hu
    exact degree_gate_same_focus_same_birth_label s t u ht0 hu0 (ht1.trans hu1.symm) he

theorem degree_gate_two_distinct_focus_type_card (A : Finset Offer) (e f : Edge) (h : e≠f) :
    (A.filter fun q=>e∈q.edges ∧ f∈q.edges).card≤1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨_,hxe,hxf⟩ := mem_filter.mp hx
  obtain ⟨_,hye,hyf⟩ := mem_filter.mp hy
  exact offer_eq_of_two_edges h hxe hxf hye hyf

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

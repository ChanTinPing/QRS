module

public import BookPrivateCavitySameMStaticTrueDegreeGateInjectiveAtomIsolation
public import BookPrivateCavitySameMStaticTrueDegreeGatePositiveTop
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def degreeGateSpokes (q : Offer) : Finset Edge := {(q.a,q.c),(q.b,q.c)}

theorem degree_gate_spokes_card (q : Offer) : (degreeGateSpokes q).card=2 := by
  unfold degreeGateSpokes
  have h : (q.a,q.c)≠(q.b,q.c) := fun he=>q.ab.ne (congrArg Prod.fst he)
  simp [h]

theorem degree_gate_spoke_top {q : Offer} {e : Edge} (he : e∈degreeGateSpokes q) : e.2=q.c := by
  simp only [degreeGateSpokes,mem_insert,mem_singleton] at he
  rcases he with rfl|rfl <;> rfl

theorem degree_gate_positive_support_shape (X : Finset Offer) :
    degreeGatePositiveSupport X=insert (0,1) (X.biUnion degreeGateSpokes) := rfl

theorem degree_gate_positive_support_card (s : DegreeGateCoverChart) (hs : degreeGateUniqueBirthTop s)
    (X : Finset Offer) (hX : X⊆s.roster) :
    (degreeGatePositiveSupport X).card=1+2*X.card := by
  have hRoot : (0,1)∉X.biUnion degreeGateSpokes := by
    intro h
    obtain ⟨q,_,he⟩ := mem_biUnion.mp h
    have h := degree_gate_spoke_top he
    change 1=q.c at h
    have ha:=q.ab; have hb:=q.bc; omega
  have hPair : (↑X : Set Offer).PairwiseDisjoint degreeGateSpokes := by
    intro q hq p hp hne
    apply disjoint_left.mpr
    intro e he hp'
    exact hne (hs q (hX hq) p (hX hp) ((degree_gate_spoke_top he).symm.trans (degree_gate_spoke_top hp')))
  rw [degree_gate_positive_support_shape,card_insert_of_not_mem hRoot,card_biUnion hPair]
  simp_rw [degree_gate_spokes_card]
  simp [mul_comm,Nat.add_comm]

theorem degree_gate_positive_support_vertices_mem (X : Finset Offer) (x : ℕ) :
    x∈degreeGateEdgeVertices (degreeGatePositiveSupport X) ↔
      x=0 ∨ x=1 ∨ ∃ q∈X,(x=q.a ∨ x=q.b ∨ x=q.c) := by
  unfold degreeGateEdgeVertices
  rw [degree_gate_positive_support_shape]
  simp only [biUnion_insert,mem_union,mem_insert,mem_singleton,mem_biUnion]
  constructor
  · rintro (h|⟨e,⟨q,hq,he⟩,he'⟩)
    · rcases h with rfl|rfl <;> simp
    · rcases mem_insert.mp he with rfl|he
      · simp only [mem_insert,mem_singleton] at he'
        exact Or.inr (Or.inr ⟨q,hq,by tauto⟩)
      · rw [mem_singleton] at he
        subst e
        simp only [mem_insert,mem_singleton] at he'
        exact Or.inr (Or.inr ⟨q,hq,by tauto⟩)
  · rintro (rfl|rfl|⟨q,hq,rfl|rfl|rfl⟩)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨(q.a,q.c),⟨q,hq,mem_insert_self _ _⟩,Or.inl rfl⟩
    · exact Or.inr ⟨(q.b,q.c),⟨q,hq,mem_insert_of_mem (mem_singleton_self _)⟩,Or.inl rfl⟩
    · exact Or.inr ⟨(q.a,q.c),⟨q,hq,mem_insert_self _ _⟩,Or.inr rfl⟩

def DegreeGateAncestral (X : Finset Offer) : Prop :=
  ∀ q∈X, (q.a,q.b)∈degreeGatePositiveSupport X

theorem degree_gate_ancestor_birth_vertices (X : Finset Offer) (H : DegreeGateAncestral X)
    (q : Offer) (hq : q∈X) :
    (q.a=0 ∨ q.a=1 ∨ q.a∈X.image Offer.c) ∧
      (q.b=0 ∨ q.b=1 ∨ q.b∈X.image Offer.c) := by
  have L (k : ℕ) : ∀ q∈X,q.c=k →
    (q.a=0 ∨ q.a=1 ∨ q.a∈X.image Offer.c) ∧
      (q.b=0 ∨ q.b=1 ∨ q.b∈X.image Offer.c) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro q hq hqk
      have hf := H q hq
      rcases mem_insert.mp hf with hf|hf
      · exact ⟨Or.inl (congrArg Prod.fst hf),Or.inr (Or.inl (congrArg Prod.snd hf))⟩
      · obtain ⟨u,hu,hU⟩ := mem_biUnion.mp hf
        have hB : q.b=u.c := degree_gate_spoke_top hU
        have hUk : u.c<k := by rw [←hB,←hqk]; exact q.bc
        have hA := ih u.c hUk u hu rfl
        have hBU : q.b∈X.image Offer.c := mem_image.mpr ⟨u,hu,hB.symm⟩
        refine ⟨?_,Or.inr (Or.inr hBU)⟩
        rcases mem_insert.mp hU with h1|h2
        · have hEq : q.a=u.a := congrArg Prod.fst h1
          rw [hEq]
          exact hA.1
        · have hEq : q.a=u.b := congrArg Prod.fst (mem_singleton.mp h2)
          rw [hEq]
          exact hA.2
  exact L q.c q hq rfl

theorem degree_gate_ancestor_vertices_card (s : DegreeGateCoverChart) (hs : degreeGateUniqueBirthTop s)
    (X : Finset Offer) (hX : X⊆s.roster) (H : DegreeGateAncestral X) :
    (degreeGateEdgeVertices (degreeGatePositiveSupport X)).card=2+X.card := by
  have hSet : degreeGateEdgeVertices (degreeGatePositiveSupport X)=insert 0 (insert 1 (X.image Offer.c)) := by
    ext x
    rw [degree_gate_positive_support_vertices_mem]
    simp only [mem_insert]
    constructor
    · rintro (h|h|⟨q,hq,hA|hB|hC⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact hA.symm ▸ (degree_gate_ancestor_birth_vertices X H q hq).1
      · exact hB.symm ▸ (degree_gate_ancestor_birth_vertices X H q hq).2
      · exact Or.inr (Or.inr (mem_image.mpr ⟨q,hq,hC.symm⟩))
    · rintro (h|h|h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · obtain ⟨q,hq,hqv⟩ := mem_image.mp h
        exact Or.inr (Or.inr ⟨q,hq,Or.inr (Or.inr hqv.symm)⟩)
  rw [hSet,card_insert_of_not_mem,card_insert_of_not_mem]
  · rw [card_image_of_injOn (fun q hq u hu h=>hs q (hX hq) u (hX hu) h)]
    omega
  · intro h
    obtain ⟨q,_,he⟩ := mem_image.mp h
    have ha := q.ab
    have hb := q.bc
    omega
  · intro h
    rcases mem_insert.mp h with h|h
    · omega
    · obtain ⟨q,_,he⟩ := mem_image.mp h
      have ha := q.ab
      have hb := q.bc
      omega
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

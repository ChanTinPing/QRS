module

public import TerminalDegreeDefectSuffixClosure
@[expose] public section

/-! A parent-first suffix of a union of two marked ancestors has the
backward reachability required by the rooted quotient argument. The
same lemma includes an entirely early branch as an empty late spine. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset Relation
noncomputable section
variable {X : Type*}

def degreeAncestryChain (links : X→X→Prop) : List X→Prop
  | []=>True
  | [_]=>True
  | a::b::xs=>links b a ∧ degreeAncestryChain links (b::xs)

theorem degree_chain_last_reaches (links : X→X→Prop) (xs : List X)
    (h : degreeAncestryChain links xs) :
    ∀ y∈xs,∃ z,xs.getLast?=some z ∧ ReflTransGen links z y := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => intro y hy; obtain rfl := List.mem_singleton.mp hy; exact ⟨y,rfl,ReflTransGen.refl⟩
    | cons w ws =>
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · obtain ⟨z,hz,hr⟩:=ih h.2 w List.mem_cons_self
        exact ⟨z,by simpa using hz,hr.tail h.1⟩
      · obtain ⟨z,hz,hr⟩:=ih h.2 y hy
        exact ⟨z,by simpa using hz,hr⟩

/-- Either spine may be empty; any spine supporting a given late birth
has an actual late endpoint. There is no missing endpoint to pay. -/
theorem degree_defect_late_spines_net
    (S : Finset ℕ) (p q : ℕ→Option ℕ) (a b : List ℕ)
    (ha : degreeAncestryChain (degreeLateParent p q) a)
    (hb : degreeAncestryChain (degreeLateParent p q) b)
    (hCov : ∀ i∈S,i∈a ∨ i∈b) :
    ∀ i∈S,∃ j,(a.getLast?=some j ∨ b.getLast?=some j) ∧
      ReflTransGen (degreeLateParent p q) j i := by
  intro i hi
  rcases hCov i hi with h|h
  · obtain ⟨j,hLast,hR⟩:=degree_chain_last_reaches _ a ha i h
    exact ⟨j,Or.inl hLast,hR⟩
  · obtain ⟨j,hLast,hR⟩:=degree_chain_last_reaches _ b hb i h
    exact ⟨j,Or.inr hLast,hR⟩

theorem degree_defect_rooted_late_spines
    (S F : Finset ℕ) (hF : F⊆S) (hProper : F≠S)
    (p q : ℕ→Option ℕ) (a b : List ℕ)
    (ha : degreeAncestryChain (degreeLateParent p q) a)
    (hb : degreeAncestryChain (degreeLateParent p q) b)
    (hCov : ∀ i∈S,i∈a ∨ i∈b) :
    (∑ i∈F,(degreeParentCharge F (p i)+degreeParentCharge F (q i)))+
      degreeParentCharge F a.getLast?*degreeParentCharge F b.getLast?≤2*F.card :=
  degree_long_internal_defect_quotient S F hF hProper p q a.getLast? b.getLast?
    (degree_defect_late_spines_net S p q a b ha hb hCov)

#print axioms degree_defect_rooted_late_spines
end
end JSP960.TerminalDegreeAdaptive

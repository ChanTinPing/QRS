module

public import TerminalDegreeDAGRoleCode
public import TerminalDegreeTwoSpineReach
@[expose] public section

/-! The marked tips really reach all retained points along ordinary
parent resources; taking a suffix only drops an initial segment. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset Relation
noncomputable section

def degreeTripleParent (ts : List (ℕ×ℕ×ℕ)) (v u : ℕ) : Prop :=
  ∃ x∈ts,x.1=v ∧ (x.2.1=u ∨ x.2.2=u)

theorem degree_chain_mono {A : Type*} (p q : A→A→Prop) (xs : List A)
    (h : degreeAncestryChain p xs) (hp : ∀ a b,p a b→q a b) :
    degreeAncestryChain q xs := by
  induction xs with
  | nil => trivial
  | cons a as ih =>
    cases as with
    | nil => trivial
    | cons b bs => exact ⟨hp b a h.1,ih h.2⟩

theorem degree_causal_triples_chain (U : Finset ℕ) (last : Option ℕ)
    (ts : List (ℕ×ℕ×ℕ)) (h : degreeCausalTriples U last ts) :
    degreeAncestryChain (degreeTripleParent ts) (ts.map Prod.fst) := by
  induction ts generalizing U last with
  | nil => trivial
  | cons a as ih =>
    cases as with
    | nil => trivial
    | cons b bs =>
      have hTail := ih (insert a.1 U) (some a.1) h.2
      exact ⟨⟨b,List.mem_cons_of_mem _ List.mem_cons_self,rfl,h.2.1.2.2.2.2 a.1 rfl⟩,
        degree_chain_mono _ _ _ hTail (by
          rintro u v ⟨x,hx,hU,hV⟩
          exact ⟨x,List.mem_cons_of_mem _ hx,hU,hV⟩)⟩

theorem degree_chain_drop {A : Type*} (p : A→A→Prop) (s : List A) (n : ℕ)
    (h : degreeAncestryChain p s) : degreeAncestryChain p (s.drop n) := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    cases s with
    | nil => trivial
    | cons a b =>
      cases b with
      | nil => simp [degreeAncestryChain]
      | cons x xs => exact ih _ h.2

theorem degree_chain_drop_last {A : Type*} (l : List A) (n : ℕ) {z : A}
    (h : (l.drop n).getLast?=some z) : l.getLast?=some z := by
  rw [List.getLast?_drop] at h
  split at h
  · contradiction
  · exact h

theorem degree_chain_cut_reach {A : Type*} (p : A→A→Prop)
    (x y : List A) (hX : degreeAncestryChain p x) (hY : degreeAncestryChain p y)
    (i j : ℕ) (v : A) (hv : v∈x.drop i ∨ v∈y.drop j) :
    ∃ z, (x.getLast?=some z ∨ y.getLast?=some z) ∧ ReflTransGen p z v := by
  rcases hv with hv|hv
  · obtain ⟨u,hu,hR⟩:=degree_chain_last_reaches _ _ (degree_chain_drop p x i hX) v hv
    exact ⟨u,Or.inl (degree_chain_drop_last x i hu),hR⟩
  · obtain ⟨u,hu,hR⟩:=degree_chain_last_reaches _ _ (degree_chain_drop p y j hY) v hv
    exact ⟨u,Or.inr (degree_chain_drop_last y j hu),hR⟩

#print axioms degree_chain_cut_reach
end
end JSP960.TerminalDegreeAdaptive

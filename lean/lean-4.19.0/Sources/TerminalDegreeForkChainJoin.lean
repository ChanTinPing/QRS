module

public import TerminalDegreeDAGForkChain
public import TerminalDegreeForkLastParent
@[expose] public section

/-! Join two causal segments as a single backwards parent chain. No
rank order between the two fork arms is needed for the reachability
certificate. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset
noncomputable section

theorem degree_chain_append {A : Type*} (q : A→A→Prop) (a b : List A)
    (ha : degreeAncestryChain q a) (hb : degreeAncestryChain q b)
    (hLink : ∀ x y,a.getLast?=some x→b.head?=some y→q y x) :
    degreeAncestryChain q (a++b) := by
  induction a with
  | nil => exact hb
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases b with
      | nil => trivial
      | cons y ys => exact ⟨hLink x y rfl rfl,hb⟩
    | cons y ys =>
      refine ⟨ha.1,ih ha.2 ?_⟩
      intro u v hu hv
      exact hLink u v hu hv

theorem degree_causal_chain_join
    (U V : Finset ℕ) (last : Option ℕ) (a b t : List (ℕ×ℕ×ℕ))
    (ha : degreeCausalTriples U last a)
    (hb : degreeCausalTriples V (a.map Prod.fst).getLast? b)
    (hA : ∀ x∈a,x∈t) (hB : ∀ x∈b,x∈t) :
    degreeAncestryChain (degreeTripleParent t) ((a++b).map Prod.fst) := by
  have hh (p : List (ℕ×ℕ×ℕ)) (hP : ∀ x∈p,x∈t) : ∀ x y,degreeTripleParent p x y→degreeTripleParent t x y := by
    rintro x y ⟨v,hv,hx,hy⟩
    exact ⟨v,hP _ hv,hx,hy⟩
  rw [List.map_append]
  apply degree_chain_append
  · exact degree_chain_mono _ _ _ (degree_causal_triples_chain U last a ha) (hh a hA)
  · exact degree_chain_mono _ _ _ (degree_causal_triples_chain V _ b hb) (hh b hB)
  · intro x y hx hy
    cases b with
    | nil => simp at hy
    | cons q qs =>
      change some q.1=some y at hy
      have he := Option.some.inj hy
      subst y
      exact ⟨q,hB _ List.mem_cons_self,rfl,hb.1.2.2.2.2 x hx⟩

#print axioms degree_causal_chain_join
end
end JSP960.TerminalDegreeAdaptive

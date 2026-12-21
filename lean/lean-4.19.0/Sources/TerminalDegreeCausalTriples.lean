module

public import TerminalDegreeChartRoles
@[expose] public section

/-! The actual typed birth chart chooses each parent from the true
earlier roster. Its two parents are distinct, and the previous birth
continues to be a parent on a single spine. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
noncomputable section

def degreeCausalTriples (U : Finset ℕ) (last : Option ℕ) :
    List (ℕ×ℕ×ℕ)→Prop
  | []=>True
  | (z,a,b)::ts=> (a∈U ∧ b∈U ∧ z∉U ∧ a≠b ∧
    (∀ y,last=some y→a=y ∨ b=y)) ∧ degreeCausalTriples (insert z U) (some z) ts

/-- Same concrete word data, but now also anchor/parent chronology
used by the rooted quotient proof. -/
theorem degree_parent_chart_causal_triples (g : Graph) (U : Finset ℕ) (last : Option ℕ)
    (zs : List ℕ) (es : List Edge) (os : List Offer)
    (h : degreeParentChart g U last zs es os) :
    ∃ triples : List (ℕ×ℕ×ℕ),triples.length=zs.length ∧
      triples.map Prod.fst=zs ∧
      os.map faceVerts=triples.map (fun w=>{w.1,w.2.1,w.2.2}) ∧
      degreeCausalTriples U last triples ∧
      ∀ v∈triples,
        v.2.1∈U∪zs.toFinset ∧ v.2.2∈U∪zs.toFinset ∧
        edge v.1 v.2.1∈g.toFinset ∧ edge v.1 v.2.2∈g.toFinset := by
  classical
  induction zs generalizing U last es os with
  | nil =>
    cases es <;> cases os
    · exact ⟨[],rfl,rfl,rfl,trivial,by simp⟩
    all_goals contradiction
  | cons z zs ih =>
    cases es with
    | nil => cases os <;> contradiction
    | cons e es =>
      cases os with
      | nil => contradiction
      | cons T os =>
        obtain ⟨tr,hl,hz,ht,hC,hA⟩:=ih (insert z U) (some z) es os h.2
        have hHead := h.1
        refine ⟨(z,e.1,e.2)::tr,by simp [hl],by simp [hz],?_,?_,?_⟩
        · simp only [List.map_cons, List.cons.injEq,ht,and_true]
          rw [hHead.2.2.2.2.2.1]
          ext a
          simp only [mem_insert,mem_singleton]
          tauto
        · exact ⟨⟨hHead.1,hHead.2.1,hHead.2.2.1,hHead.2.2.2.1,hHead.2.2.2.2.1⟩,hC⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl|hw
          · exact ⟨mem_union_left _ hHead.1,mem_union_left _ hHead.2.1,
              hHead.2.2.2.2.2.2.1,hHead.2.2.2.2.2.2.2⟩
          · have hh := hA w hw
            have hIncl : (insert z U)∪zs.toFinset⊆U∪(z::zs).toFinset := by
              intro x hx
              simp only [mem_union,mem_insert,List.toFinset_cons] at hx ⊢
              tauto
            exact ⟨hIncl hh.1,hIncl hh.2.1,hh.2.2⟩

theorem degree_causal_triples_indexed (U : Finset ℕ) (last : Option ℕ) (ts : List (ℕ×ℕ×ℕ))
    (h : degreeCausalTriples U last ts) :
    ∀ i : Fin ts.length,
      (ts.get i).2.1∈U∪((ts.take i.val).map Prod.fst).toFinset ∧
      (ts.get i).2.2∈U∪((ts.take i.val).map Prod.fst).toFinset ∧
      (ts.get i).2.1≠(ts.get i).2.2 := by
  classical
  induction ts generalizing U last with
  | nil => exact fun i=>Fin.elim0 i
  | cons v vs ih =>
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact ⟨mem_union_left _ h.1.1,mem_union_left _ h.1.2.1,h.1.2.2.2.1⟩
    · obtain ⟨hp,hq,hn⟩:=ih (insert v.1 U) (some v.1) h.2 j
      have hInc : (insert v.1 U)∪((vs.take j.val).map Prod.fst).toFinset⊆
          U∪(((v::vs).take j.succ.val).map Prod.fst).toFinset := by
        intro x hx
        simp only [Fin.val_succ,List.take_succ_cons,List.map_cons,List.toFinset_cons,
          mem_union,mem_insert] at hx ⊢
        tauto
      exact ⟨hInc hp,hInc hq,hn⟩

theorem degree_causal_triples_previous (U : Finset ℕ) (last : Option ℕ)
    (ts : List (ℕ×ℕ×ℕ)) (h : degreeCausalTriples U last ts) :
    ∀ i : Fin ts.length, 0 < i.val →
      ∃ j : Fin ts.length,j.val+1=i.val ∧
        ((ts.get i).2.1=(ts.get j).1 ∨ (ts.get i).2.2=(ts.get j).1) := by
  induction ts generalizing U last with
  | nil => exact fun i=>Fin.elim0 i
  | cons v vs ih =>
    intro i
    refine Fin.cases (by simp) (fun k hk=>?_) i
    by_cases h0 : k.val=0
    · let j : Fin (v::vs).length := ⟨0,by simp⟩
      refine ⟨j,by simpa [j] using h0,?_⟩
      cases vs with
      | nil => exact Fin.elim0 k
      | cons w ws =>
        have hk0 : k=⟨0,by simp⟩ := Fin.ext h0
        subst k
        exact h.2.1.2.2.2.2 v.1 rfl
    · obtain ⟨j,hJ,hP⟩:=ih (insert v.1 U) (some v.1) h.2 k (Nat.pos_of_ne_zero h0)
      exact ⟨j.succ,by simp; omega,hP⟩

#print axioms degree_causal_triples_previous
#print axioms degree_causal_triples_indexed
end
end JSP960.TerminalDegreeAdaptive

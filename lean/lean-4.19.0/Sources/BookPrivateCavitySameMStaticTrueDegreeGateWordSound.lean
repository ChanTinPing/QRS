module

public import BookPrivateCavitySameMStaticTrueDegreeGateAddressCoherent
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def degreeGateWordEnd (e : Edge) (A : List (Offer×Edge)) : Edge :=
  (A.getLast?.map Prod.snd).getD e

def degreeGateWordLast (t : Option Offer) (A : List (Offer×Edge)) : Option Offer :=
  match A.getLast? with
  | none=>t
  | some p=>some p.1

theorem degree_gate_allowed_word_snoc (T : Finset Offer) (A : List (Offer×Edge))
    (e : Edge) (p : Option Offer) (t : Offer) (r : Edge) :
    degreeGateAllowedWord T e p (A++[(t,r)]) ↔
      degreeGateAllowedWord T e p A ∧ t∈T ∧ some t≠degreeGateWordLast p A ∧
      degreeGateWordEnd e A∈t.edges ∧ r∈t.edges ∧ r≠degreeGateWordEnd e A := by
  induction A generalizing e p with
  | nil => simp [degreeGateAllowedWord,degreeGateWordEnd,degreeGateWordLast]
  | cons z A ih =>
    obtain ⟨u,v⟩ := z
    cases A with
    | nil => simp [degreeGateAllowedWord,degreeGateWordEnd,degreeGateWordLast,and_assoc]
    | cons a A =>
      have hTail := ih v (some u)
      cases hlast : (a::A).getLast? with
      | none => simp at hlast
      | some z =>
        simp only [List.cons_append,degreeGateAllowedWord,degreeGateWordEnd,degreeGateWordLast,
          List.getLast?_cons_cons,hlast,Option.map_some,Option.getD_some] at hTail ⊢
        tauto

theorem degree_gate_address_current (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (e : Edge) (he : e∈s.graph) :
    degreeGateWordEnd (degreeGatePaintEdge s.φ (0,1)) (degreeGateResourceAddress s hs e he)=
      degreeGatePaintEdge s.φ e := by
  by_cases h : e=(0,1)
  · subst e; simp [degree_gate_resource_address_root,degreeGateWordEnd]
  · rw [degree_gate_resource_address_step s hs e he h]
    simp [degreeGateWordEnd]

theorem degree_gate_birth_no_backtrack (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (T : Offer) (hT : T∈s.roster) :
    some (s.physical T)≠degreeGateWordLast none
      (degreeGateResourceAddress s hs (degreeGateBirthParent T) (s.live T hT).1) := by
  let e := degreeGateBirthParent T
  have he : e∈s.graph := (s.live T hT).1
  by_cases hR : e=(0,1)
  · have hh : degreeGateResourceAddress s hs e he=[] := by
      rw [degreeGateResourceAddress,dite_eq_left hR]
    change some (s.physical T)≠degreeGateWordLast none (degreeGateResourceAddress s hs e he)
    simp [hh,degreeGateWordLast]
  · let u := degreeGateBirthOf hs e he hR
    obtain ⟨hu,hC⟩ := degree_gate_birth_of_spec hs e he hR
    change degreeGateBirthChild u e at hC
    have hh := degree_gate_birth_last_address s hs u hu e he hC
    change some (s.physical T)≠degreeGateWordLast none (degreeGateResourceAddress s hs e he)
    unfold degreeGateWordLast
    rw [hh]
    intro hEq
    have hE := Option.some.inj hEq
    have heT : e∈T.edges := by simp [e,degreeGateBirthParent,Offer.edges]
    have heu : e∈u.edges := by
      rcases hC with hc|hc
      · exact (congrArg (fun z=>z∈u.edges) hc).mpr (by simp [Offer.edges])
      · exact (congrArg (fun z=>z∈u.edges) hc).mpr (by simp [Offer.edges])
    have hSame := s.localUnique T hT u hu hE ⟨e,heT,heu⟩
    have hTop := degree_gate_child_top u e hC
    have hLt : e.2<T.c := T.bc
    rw [←hSame] at hTop
    exact hLt.ne hTop

/-- Every canonical synthetic address is a legal nonbacktracking word
in the real type catalog; this is the reverse of the constructive lift. -/
theorem degree_gate_address_allowed (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (T : Finset Offer) (hT : degreeGateTyped s T) (e : Edge) (he : e∈s.graph) :
    degreeGateAllowedWord T (degreeGatePaintEdge s.φ (0,1)) none (degreeGateResourceAddress s hs e he) := by
  generalize hx : e.2=k
  induction k using Nat.strong_induction_on generalizing e with
  | ind k ih =>
    by_cases hR : e=(0,1)
    · subst e
      rw [degree_gate_resource_address_root]
      trivial
    · let t := degreeGateBirthOf hs e he hR
      obtain ⟨ht,hC⟩ := degree_gate_birth_of_spec hs e he hR
      change degreeGateBirthChild t e at hC
      have hParent := degree_gate_tree_parent_decreases s e t ht hC
      let f := degreeGateBirthParent t
      have hf : f∈s.graph := hParent.1
      have hPrev := ih f.2 (hParent.2.trans_le hx.le) f hf rfl
      rw [degree_gate_birth_address_of_known s hs t ht e he hC,degree_gate_allowed_word_snoc]
      rw [degree_gate_address_current]
      have hE : e∈t.edges := by
        rcases hC with hc|hc
        · exact (congrArg (fun z=>z∈t.edges) hc).mpr (by simp [Offer.edges])
        · exact (congrArg (fun z=>z∈t.edges) hc).mpr (by simp [Offer.edges])
      have hF : f∈t.edges := by simp [f,degreeGateBirthParent,Offer.edges]
      have hφE := mem_image_of_mem (degreeGatePaintEdge s.φ) (List.mem_toFinset.mpr hE)
      have hφF := mem_image_of_mem (degreeGatePaintEdge s.φ) (List.mem_toFinset.mpr hF)
      rw [s.label t ht] at hφE hφF
      refine ⟨hPrev,hT t ht,degree_gate_birth_no_backtrack s hs t ht,
        List.mem_toFinset.mp hφF,List.mem_toFinset.mp hφE,?_⟩
      intro heq
      have h := (degree_gate_local_edge_bijective s t ht).2.1 (List.mem_toFinset.mpr hE)
        (List.mem_toFinset.mpr hF) heq
      have hLt := hParent.2
      rw [h] at hLt
      exact (Nat.lt_irrefl _) hLt
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

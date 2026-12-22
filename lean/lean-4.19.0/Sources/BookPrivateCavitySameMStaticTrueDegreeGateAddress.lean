module

public import BookPrivateCavitySameMStaticTrueDegreeGateTreeChart
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def degreeGateBirthOf {s : DegreeGateCoverChart} (hs : DegreeGateTreeChart s)
    (e : Edge) (he : e∈s.graph) (hne : e≠(0,1)) : Offer :=
  Classical.choose (hs.unique_birth e he hne)

theorem degree_gate_birth_of_spec {s : DegreeGateCoverChart} (hs : DegreeGateTreeChart s)
    (e : Edge) (he : e∈s.graph) (hne : e≠(0,1)) :
    degreeGateBirthOf hs e he hne∈s.roster ∧ degreeGateBirthChild (degreeGateBirthOf hs e he hne) e :=
  (Classical.choose_spec (hs.unique_birth e he hne)).1

/-- A canonical physical word: each letter names the actual triangle
type and which of its two new physical resources the path follows.
Distinct synthetic resources cannot share this rooted word even when
their physical vertex labels repeat. -/
def degreeGateResourceAddress (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (e : Edge) (he : e∈s.graph) : List (Offer×Edge) :=
  if h : e=(0,1) then [] else
    let t := degreeGateBirthOf hs e he h
    let ht := degree_gate_birth_of_spec hs e he h
    let hParent := degree_gate_tree_parent_decreases s e t ht.1 ht.2
    degreeGateResourceAddress s hs (degreeGateBirthParent t) hParent.1 ++
      [(s.physical t, degreeGatePaintEdge s.φ e)]
termination_by e.2
decreasing_by exact hParent.2

theorem degree_gate_resource_address_root (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s) :
    degreeGateResourceAddress s hs (0,1) hs.root_mem=[] := by
  rw [degreeGateResourceAddress,dite_eq_left rfl]

theorem degree_gate_resource_address_step (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (e : Edge) (he : e∈s.graph) (hne : e≠(0,1)) :
    let t := degreeGateBirthOf hs e he hne
    let ht := degree_gate_birth_of_spec hs e he hne
    let hParent := degree_gate_tree_parent_decreases s e t ht.1 ht.2
    degreeGateResourceAddress s hs e he =
      degreeGateResourceAddress s hs (degreeGateBirthParent t) hParent.1 ++
        [(s.physical t,degreeGatePaintEdge s.φ e)] := by
  rw [degreeGateResourceAddress,dite_eq_right hne]

theorem degree_gate_resource_address_injective (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (e f : Edge) (he : e∈s.graph) (hf : f∈s.graph)
    (hEq : degreeGateResourceAddress s hs e he=degreeGateResourceAddress s hs f hf) : e=f := by
  generalize hx : e.2=k
  induction k using Nat.strong_induction_on generalizing e f with
  | ind k ih =>
    by_cases hE : e=(0,1)
    · subst e
      by_cases hF : f=(0,1)
      · exact hF.symm
      · rw [degree_gate_resource_address_root,degree_gate_resource_address_step s hs f hf hF] at hEq
        simp at hEq
    · by_cases hF : f=(0,1)
      · subst f
        rw [degree_gate_resource_address_root,degree_gate_resource_address_step s hs e he hE] at hEq
        simp at hEq
      · let a := degreeGateBirthOf hs e he hE
        let b := degreeGateBirthOf hs f hf hF
        have ha := degree_gate_birth_of_spec hs e he hE
        have hb := degree_gate_birth_of_spec hs f hf hF
        let ea := degreeGateBirthParent a
        let fb := degreeGateBirthParent b
        have hEA := degree_gate_tree_parent_decreases s e a ha.1 ha.2
        have hFB := degree_gate_tree_parent_decreases s f b hb.1 hb.2
        rw [degree_gate_resource_address_step s hs e he hE,degree_gate_resource_address_step s hs f hf hF] at hEq
        change degreeGateResourceAddress s hs ea hEA.1 ++ [(s.physical a,degreeGatePaintEdge s.φ e)] =
          degreeGateResourceAddress s hs fb hFB.1 ++ [(s.physical b,degreeGatePaintEdge s.φ f)] at hEq
        have hLast := congrArg List.getLast? hEq
        have hMark : (s.physical a,degreeGatePaintEdge s.φ e)=(s.physical b,degreeGatePaintEdge s.φ f) := by
          simpa using hLast
        rw [hMark] at hEq
        have hParents := List.append_cancel_right hEq
        have hPar : ea=fb := ih ea.2 (hEA.2.trans_le hx.le) ea fb hEA.1 hFB.1 hParents rfl
        have haParent : ea∈a.edges := by simp [ea,degreeGateBirthParent,Offer.edges]
        have hbParent : ea∈b.edges := by rw [hPar]; simp [fb,degreeGateBirthParent,Offer.edges]
        have hAB := s.localUnique a ha.1 b hb.1 (congrArg Prod.fst hMark) ⟨ea,haParent,hbParent⟩
        have hChild (z : Edge) (p : Offer) (h : degreeGateBirthChild p z) : z∈p.edges := by
          rcases h with hm|hm
          · exact (congrArg (fun x=>x∈p.edges) hm).mpr (by simp [Offer.edges])
          · exact (congrArg (fun x=>x∈p.edges) hm).mpr (by simp [Offer.edges])
        have hec : e∈a.edges := hChild e a ha.2
        have hfc : f∈a.edges := (congrArg (fun t=>f∈t.edges) hAB).mpr (hChild f b hb.2)
        exact (degree_gate_local_edge_bijective s a ha.1).2.1
          (List.mem_toFinset.mpr hec) (List.mem_toFinset.mpr hfc) (congrArg Prod.snd hMark)
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

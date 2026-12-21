module

public import TrueFourCycleLongInjectiveTrunkRosterLift
public import TrueFourCycleLongInjectiveForkAnchor
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def longInjectiveActualForkRoles (e : Edge) (t : Offer) : Finset (Edge×Edge×ℕ) :=
  (degreeGateFirstChildren e t×ˢdegreeGateFirstChildren e t).biUnion fun p=>
    (longInjectiveEdgeEnds p.1∩longInjectiveEdgeEnds p.2).map
      ⟨fun u=>(p.1,p.2,u),fun _ _ h=>congrArg (fun z : Edge×Edge×ℕ=>z.2.2) h⟩

theorem longInjective_actual_fork_roles_mem (e : Edge) (t : Offer)
    (p : Edge×Edge×ℕ) :
    p∈longInjectiveActualForkRoles e t ↔
      p.1∈degreeGateFirstChildren e t ∧ p.2.1∈degreeGateFirstChildren e t ∧
      p.2.2∈longInjectiveEdgeEnds p.1 ∧ p.2.2∈longInjectiveEdgeEnds p.2.1 := by
  rcases p with ⟨f,g,u⟩
  constructor
  · intro hp
    obtain ⟨⟨f',g'⟩,hK,hM⟩ := mem_biUnion.mp hp
    obtain ⟨u',hu,he⟩ := mem_map.mp hM
    have hEq := Prod.mk.inj he
    have hEq' := Prod.mk.inj hEq.2
    obtain ⟨rfl,rfl,rfl⟩ := (show f'=f ∧ g'=g ∧ u'=u from ⟨hEq.1,hEq'.1,hEq'.2⟩)
    exact ⟨(mem_product.mp hK).1,(mem_product.mp hK).2,(mem_inter.mp hu).1,(mem_inter.mp hu).2⟩
  · rintro ⟨hf,hg,hu,hv⟩
    exact mem_biUnion.mpr ⟨(f,g),mem_product.mpr ⟨hf,hg⟩,
      mem_map.mpr ⟨u,mem_inter.mpr ⟨hu,hv⟩,rfl⟩⟩

theorem longInjective_edge_ends (a b : ℕ) :
    longInjectiveEdgeEnds (edge a b)={a,b} := by
  rcases le_total a b with h|h
  · simp [longInjectiveEdgeEnds,edge_of_le h]
  · rw [edge_comm a b,edge_of_le h]
    ext v; simp [longInjectiveEdgeEnds,or_comm]

/-- The actual positive common fork always offers exactly six
ordered child/anchor roles. There is no factor for the closing
offer and no quotient by swapping its two distinct raw words. -/
theorem longInjective_actual_fork_roles_count (e : Edge) (t : Offer)
    (hSort : e.1<e.2) (he : e∈t.edges) :
    (longInjectiveActualForkRoles e t).card=6 := by
  let z := degreeGateThird e t
  let a := edge e.1 z
  let b := edge e.2 z
  have H := degree_gate_third_desc e t he
  have hNe : a≠b := by
    intro h
    rcases edge_eq_iff.mp h with h|h
    · exact hSort.ne h.1
    · exact H.1 h.1.symm
  have hCh : degreeGateFirstChildren e t={a,b} := H.2.2
  have hA : longInjectiveEdgeEnds a={z,e.1} := by rw [longInjective_edge_ends]; ext v; simp [or_comm]
  have hB : longInjectiveEdgeEnds b={z,e.2} := by rw [longInjective_edge_ends]; ext v; simp [or_comm]
  have hD₁ := longInjective_same_child_anchors z e.1 e.2 H.1 H.2.1 (0:Fin 2)
  have hD₂ := longInjective_same_child_anchors z e.1 e.2 H.1 H.2.1 (1:Fin 2)
  have hC₁ := longInjective_distinct_child_anchor z e.1 e.2 H.1 H.2.1 hSort.ne
    (0:Fin 2) 1 (by decide)
  have hC₂ := longInjective_distinct_child_anchor z e.1 e.2 H.1 H.2.1 hSort.ne
    (1:Fin 2) 0 (by decide)
  have hD₁' : (({z,e.1}:Finset ℕ)∩{z,e.1}).card=2 := by
    simpa [longInjectiveChildEndpoints] using hD₁
  have hD₂' : (({z,e.2}:Finset ℕ)∩{z,e.2}).card=2 := by
    simpa [longInjectiveChildEndpoints] using hD₂
  have hC₁' : (({z,e.1}:Finset ℕ)∩{z,e.2}).card=1 := by
    simpa [longInjectiveChildEndpoints] using congrArg Finset.card hC₁
  have hC₂' : (({z,e.2}:Finset ℕ)∩{z,e.1}).card=1 := by
    simpa [longInjectiveChildEndpoints] using congrArg Finset.card hC₂
  unfold longInjectiveActualForkRoles
  rw [card_biUnion]
  · simp only [card_map,sum_product,hCh]
    simp only [sum_insert (show a ∉ ({b}:Finset Edge) by simpa using hNe),sum_singleton,hA,hB,hD₁',hD₂',hC₁',hC₂']
    rfl
  · intro q hq r hr hqr
    apply disjoint_left.mpr
    intro p hp hp'
    obtain ⟨u,_,h₁⟩ := mem_map.mp hp
    obtain ⟨v,_,h₂⟩ := mem_map.mp hp'
    apply hqr
    exact congrArg (fun p : Edge×Edge×ℕ=>(p.1,p.2.1)) (h₁.trans h₂.symm)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

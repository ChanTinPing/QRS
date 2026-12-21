module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedWalkGeometry
public import BookJointSurvivalGeometry
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.BookJointSurvival
open scoped Classical
noncomputable section

def degreeGateEdgeEnds (e : Edge) : Finset ℕ := {e.1,e.2}

theorem degree_gate_offered_edges_common_end {q : Offer} {e f : Edge}
    (he : e∈q.edges) (hf : f∈q.edges) :
    ∃ x,x∈degreeGateEdgeEnds e ∧ x∈degreeGateEdgeEnds f := by
  obtain ⟨a,b,c,hab,hbc⟩ := q
  simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at he hf
  rcases he with rfl|rfl|rfl <;> rcases hf with rfl|rfl|rfl <;>
    simp only [degreeGateEdgeEnds,mem_insert,mem_singleton]
  · exact ⟨a, by simp⟩
  · exact ⟨b, by simp⟩
  · exact ⟨a, by simp⟩
  · exact ⟨b, by simp⟩
  · exact ⟨b, by simp⟩
  · exact ⟨c, by simp⟩
  · exact ⟨a, by simp⟩
  · exact ⟨c, by simp⟩
  · exact ⟨a, by simp⟩

theorem degree_gate_edge_from_two_ends {e : Edge} {x y : ℕ}
    (he : e.1<e.2) (hx : x∈degreeGateEdgeEnds e) (hy : y∈degreeGateEdgeEnds e) (hxy : x≠y) :
    e=canonicalEdge x y := by
  rcases e with ⟨u,v⟩
  simp only [degreeGateEdgeEnds,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact False.elim (hxy rfl)
  · simp [canonicalEdge,min_eq_left he.le,max_eq_right he.le]
  · simp [canonicalEdge,min_eq_right he.le,max_eq_left he.le]
  · exact False.elim (hxy rfl)

theorem degree_gate_pick_other_end {e : Edge} {x : ℕ}
    (he : e.1<e.2) (hx : x∈degreeGateEdgeEnds e) :
    ∃ y,y∈degreeGateEdgeEnds e ∧ x≠y ∧ e=canonicalEdge x y := by
  simp only [degreeGateEdgeEnds,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact ⟨e.2,by simp [degreeGateEdgeEnds],he.ne,
      degree_gate_edge_from_two_ends he (by simp [degreeGateEdgeEnds]) (by simp [degreeGateEdgeEnds]) he.ne⟩
  · exact ⟨e.1,by simp [degreeGateEdgeEnds],he.ne.symm,
      degree_gate_edge_from_two_ends he (by simp [degreeGateEdgeEnds]) (by simp [degreeGateEdgeEnds]) he.ne.symm⟩

private theorem degree_gate_ends_in_face {e : Edge} {q : Offer} (he : e∈q.edges)
    {x : ℕ} (hx : x∈degreeGateEdgeEnds e) : x∈faceVerts q := by
  have H := face_edge_endpoints (mem_faceEdges.mpr he)
  simp only [degreeGateEdgeEnds,mem_insert,mem_singleton] at hx
  exact hx.elim (fun h=>h.symm ▸ H.1) (fun h=>h.symm ▸ H.2)

theorem degree_gate_edge_triangle_is_face_or_k4 (G : Graph) (T : Finset Offer)
    (hT : ∀ q∈T,Eligible G q)
    (e f j : Edge)
    (hef : degreeGateAdjWitness T e f) (hfj : degreeGateAdjWitness T f j)
    (hje : degreeGateAdjWitness T j e) :
    (∃ q∈T,e∈q.edges ∧ f∈q.edges ∧ j∈q.edges) ∨
    (∃ x a b c : ℕ,x≠a ∧ x≠b ∧ x≠c ∧ a≠b ∧ a≠c ∧ b≠c ∧
      e=canonicalEdge x a ∧ f=canonicalEdge x b ∧ j=canonicalEdge x c ∧
      canonicalEdge a b∈G ∧ canonicalEdge a c∈G ∧ canonicalEdge b c∈G) := by
  obtain ⟨hefn,q,hq,he,hf⟩ := hef
  obtain ⟨hfjn,u,hu,hfu,hju⟩ := hfj
  obtain ⟨hjen,v,hv,hjv,hev⟩ := hje
  have hOrd {t : Offer} {e : Edge} (he : e∈t.edges) : e.1<e.2 := by
    simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · exact t.ab
    · exact t.bc
    · exact t.ab.trans t.bc
  have heO := hOrd he
  have hfO := hOrd hf
  have hjO := hOrd hju
  by_cases hAll : ∃ x,x∈degreeGateEdgeEnds e ∧ x∈degreeGateEdgeEnds f ∧ x∈degreeGateEdgeEnds j
  · right
    obtain ⟨x,hx1,hx2,hx3⟩ := hAll
    obtain ⟨a,ha,hxa,hea⟩ := degree_gate_pick_other_end heO hx1
    obtain ⟨b,hb,hxb,hfb⟩ := degree_gate_pick_other_end hfO hx2
    obtain ⟨c,hc,hxc,hjc⟩ := degree_gate_pick_other_end hjO hx3
    have hab : a≠b := fun h=>hefn (hea.trans (h ▸ hfb.symm))
    have hac : a≠c := fun h=>hjen (hjc.trans (h.symm ▸ hea.symm))
    have hbc : b≠c := fun h=>hfjn (hfb.trans (h ▸ hjc.symm))
    have hClose (p : Offer) (hp : p∈T) (s t : Edge) (hs : s∈p.edges) (ht : t∈p.edges)
        (m n : ℕ) (hm : m∈degreeGateEdgeEnds s) (hn : n∈degreeGateEdgeEnds t) (hmn : m≠n) :
        canonicalEdge m n∈G :=
      eligible_iff_edges.mp (hT p hp) _ (mem_faceEdges.mp
        (edge_mem_faceEdges_iff.mpr ⟨degree_gate_ends_in_face hs hm,degree_gate_ends_in_face ht hn,hmn⟩))
    exact ⟨x,a,b,c,hxa,hxb,hxc,hab,hac,hbc,hea,hfb,hjc,
      hClose q hq e f he hf a b ha hb hab,
      hClose v hv e j hev hjv a c ha hc hac,
      hClose u hu f j hfu hju b c hb hc hbc⟩
  · left
    obtain ⟨x,hxe,hxf⟩ := degree_gate_offered_edges_common_end he hf
    obtain ⟨y,hyf,hyj⟩ := degree_gate_offered_edges_common_end hfu hju
    obtain ⟨z,hzj,hze⟩ := degree_gate_offered_edges_common_end hjv hev
    have hyz : y≠z := fun h=>hAll ⟨y,h.symm ▸ hze,hyf,hyj⟩
    have hj' := degree_gate_edge_from_two_ends hjO hyj hzj hyz
    refine ⟨q,hq,he,hf,?_⟩
    rw [hj']
    exact mem_faceEdges.mp (edge_mem_faceEdges_iff.mpr
      ⟨degree_gate_ends_in_face hf hyf,degree_gate_ends_in_face he hze,hyz⟩)

#print axioms degree_gate_edge_triangle_is_face_or_k4

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

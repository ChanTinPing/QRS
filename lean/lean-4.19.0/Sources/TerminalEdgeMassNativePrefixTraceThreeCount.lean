module

public import TerminalEdgeMassNativePrefixTraceThreeGeometry
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

def degreeGateOrderedK4 (G : Graph) (V : Finset ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (V ×ˢ (V ×ˢ (V ×ˢ V))).filter fun (x,a,b,c) =>
    x≠a ∧ x≠b ∧ x≠c ∧ a≠b ∧ a≠c ∧ b≠c ∧
    canonicalEdge x a∈G ∧ canonicalEdge x b∈G ∧ canonicalEdge x c∈G ∧
    canonicalEdge a b∈G ∧ canonicalEdge a c∈G ∧ canonicalEdge b c∈G

def degreeGateTraceThreeRoster (G : Graph) (T : Finset Offer) : Finset (Edge × Edge × Edge) :=
  (G.toFinset ×ˢ (G.toFinset ×ˢ G.toFinset)).filter fun (e,f,j) =>
    degreeGateAdjWitness T e f ∧ degreeGateAdjWitness T f j ∧ degreeGateAdjWitness T j e

theorem degree_gate_trace_three_card (G : Graph) (T : Finset Offer) (V : Finset ℕ)
    (hT : ∀ q∈T,Eligible G q) (hV : ∀ e∈G,e.1∈V ∧ e.2∈V) :
    (degreeGateTraceThreeRoster G T).card ≤ 27*T.card+(degreeGateOrderedK4 G V).card := by
  classical
  let A : Offer → Finset (Edge × Edge × Edge) := fun q =>
    q.edges.toFinset ×ˢ (q.edges.toFinset ×ˢ q.edges.toFinset)
  let B := (degreeGateOrderedK4 G V).image
    fun (x,a,b,c) => (canonicalEdge x a,canonicalEdge x b,canonicalEdge x c)
  have hS : degreeGateTraceThreeRoster G T ⊆ T.biUnion A ∪ B := by
    rintro ⟨e,f,j⟩ h
    obtain ⟨hG,hef,hfj,hje⟩ := mem_filter.mp h
    simp only [mem_product,List.mem_toFinset] at hG
    rcases degree_gate_edge_triangle_is_face_or_k4 G T hT e f j hef hfj hje with H|H
    · obtain ⟨q,hq,he,hf,hj⟩ := H
      exact mem_union_left _ (mem_biUnion.mpr ⟨q,hq,
        mem_product.mpr ⟨List.mem_toFinset.mpr he,mem_product.mpr
        ⟨List.mem_toFinset.mpr hf,List.mem_toFinset.mpr hj⟩⟩⟩)
    · obtain ⟨x,a,b,c,hxa,hxb,hxc,hab,hac,hbc,he,hf,hj,ha,hb,hc⟩ := H
      have ends (u v : ℕ) (hh : canonicalEdge u v∈G) : u∈V ∧ v∈V := by
        have hh' := hV _ hh
        by_cases h : u≤v
        · simpa [canonicalEdge,min_eq_left h,max_eq_right h] using hh'
        · have h' := le_of_not_ge h
          rw [show (canonicalEdge u v).1=v by simp [canonicalEdge,min_eq_right h'],
              show (canonicalEdge u v).2=u by simp [canonicalEdge,max_eq_left h']] at hh'
          exact hh'.symm
      have H1 := ends x a (he ▸ hG.1)
      have H2 := ends x b (hf ▸ hG.2.1)
      have H3 := ends x c (hj ▸ hG.2.2)
      exact mem_union_right _ (mem_image.mpr ⟨(x,a,b,c),
        mem_filter.mpr ⟨mem_product.mpr ⟨H1.1,mem_product.mpr ⟨H1.2,
          mem_product.mpr ⟨H2.2,H3.2⟩⟩⟩,
          hxa,hxb,hxc,hab,hac,hbc,he ▸ hG.1,hf ▸ hG.2.1,hj ▸ hG.2.2,ha,hb,hc⟩,
        by simp [he,hf,hj]⟩)
  refine (card_le_card hS).trans ((card_union_le _ _).trans ?_)
  apply Nat.add_le_add
  · rw [Nat.mul_comm]
    apply card_biUnion_le_card_mul
    intro q _
    change ((q.edges.toFinset ×ˢ (q.edges.toFinset ×ˢ q.edges.toFinset)).card) ≤ 27
    rw [card_product,card_product]
    have hq := List.toFinset_card_le (l := q.edges)
    simp only [Offer.edges,List.length_cons,List.length_nil] at hq
    exact Nat.mul_le_mul hq (Nat.mul_le_mul hq hq)
  · exact card_image_le

#print axioms degree_gate_trace_three_card
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

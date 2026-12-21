module

public import TerminalEdgeMassNativePrefixTraceThreeCount
public import BookPrivateCavityPhysicalComplete
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedColumnActual
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.BookJointSurvival
open scoped Classical
noncomputable section

private theorem degree_gate_three_labels_offer (a b c : ℕ) (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    ∃ q : Offer, faceVerts q={a,b,c} := by
  by_cases h1 : a<b <;> by_cases h2 : a<c <;> by_cases h3 : b<c
  · exact ⟨⟨a,b,c,h1,h3⟩,rfl⟩
  · exact ⟨⟨a,c,b,h2,by omega⟩,by ext z; simp only [mem_faceVerts,mem_insert,mem_singleton]; tauto⟩
  · exfalso; omega
  · exact ⟨⟨c,a,b,by omega,h1⟩,by ext z; simp only [mem_faceVerts,mem_insert,mem_singleton]; tauto⟩
  · exact ⟨⟨b,a,c,by omega,h2⟩,by ext z; simp only [mem_faceVerts,mem_insert,mem_singleton]; tauto⟩
  · exfalso; omega
  · exact ⟨⟨b,c,a,h3,by omega⟩,by ext z; simp only [mem_faceVerts,mem_insert,mem_singleton]; tauto⟩
  · exact ⟨⟨c,b,a,by omega,by omega⟩,by ext z; simp only [mem_faceVerts,mem_insert,mem_singleton]; tauto⟩

private theorem degree_gate_live_three_labels (N : ℕ) (G : Graph) (a b c : ℕ)
    (ha : a<N) (hb : b<N) (hc : c<N) (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (h1 : canonicalEdge a b∈G) (h2 : canonicalEdge a c∈G) (h3 : canonicalEdge b c∈G) :
    ∃ q∈liveProposals (physicalCompleteOffers N) G,faceVerts q={a,b,c} := by
  obtain ⟨q,H⟩ := degree_gate_three_labels_offer a b c hab hac hbc
  refine ⟨q,mem_filter.mpr ⟨mem_physicalCompleteOffers.mpr ?_,eligible_iff_edges.mpr ?_⟩,H⟩
  · rw [H]
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> exact mem_range.mpr (by assumption)
  · intro e he
    have hh := face_edge_endpoints (mem_faceEdges.mpr he)
    rw [H] at hh
    have ho : e.1<e.2 := by
      simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl
      · exact q.ab
      · exact q.bc
      · exact q.ab.trans q.bc
    simp only [mem_insert,mem_singleton] at hh
    have sym (u v : ℕ) : canonicalEdge u v=canonicalEdge v u := by
      simp [canonicalEdge,min_comm,max_comm]
    have H' : e=canonicalEdge e.1 e.2 := by
      simp [canonicalEdge,min_eq_left ho.le,max_eq_right ho.le]
    rcases hh.1 with h|h|h <;> rcases hh.2 with j|j|j <;>
      first | omega | (rw [H',h,j]; first | assumption | rw [sym]; assumption)

def degreeGateFaceOuterTuples (q : Offer) : Finset (ℕ × ℕ × ℕ) :=
  ((faceVerts q) ×ˢ ((faceVerts q) ×ˢ (faceVerts q))).filter
    fun (a,b,c) => a≠b ∧ a≠c ∧ b≠c

def degreeGateFaceK4Roster (N : ℕ) (G : Graph) (q : Offer) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (degreeGateFaceOuterTuples q).biUnion fun t =>
    (degreeGateTripleLabelSet N G t.1 t.2.1 t.2.2).image fun x => (x,t)

theorem degree_gate_k4_of_no_large_upper (N r : ℕ) (G : Graph)
    (hG : ∀ e∈G,e.1<e.2) (hN : ¬degreeGateTripleLarge N r G) :
    (degreeGateOrderedK4 G (range N)).card ≤
      (liveProposals (physicalCompleteOffers N) G).card*(27*r) := by
  classical
  let T := liveProposals (physicalCompleteOffers N) G
  have hsub : degreeGateOrderedK4 G (range N) ⊆ T.biUnion (degreeGateFaceK4Roster N G) := by
    rintro ⟨x,a,b,c⟩ hp
    obtain ⟨hV,_,_,_,hab,hac,hbc,hxa,hxb,hxc,ha,hc,hb⟩ := mem_filter.mp hp
    simp only [mem_product,mem_range] at hV
    obtain ⟨q,hq,V⟩ := degree_gate_live_three_labels N G a b c
      hV.2.1 hV.2.2.1 hV.2.2.2 hab hac hbc ha hc hb
    have H : (a,b,c)∈degreeGateFaceOuterTuples q := by
      simp [degreeGateFaceOuterTuples,V,hab,hac,hbc]
    apply mem_biUnion.mpr
    refine ⟨q,hq,mem_biUnion.mpr ⟨(a,b,c),H,mem_image.mpr ⟨x,?_,rfl⟩⟩⟩
    simp only [degreeGateTripleLabelSet,mem_filter,mem_range]
    have sym (u v : ℕ) : canonicalEdge u v=canonicalEdge v u := by
      simp [canonicalEdge,min_comm,max_comm]
    exact ⟨hV.1,(sym x a) ▸ hxa,(sym x b) ▸ hxb,(sym x c) ▸ hxc⟩
  refine (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ ?_)
  intro q hq
  have HH : (degreeGateFaceOuterTuples q).card ≤ 27 := by
    refine (card_filter_le _ _).trans ?_
    rw [card_product,card_product,faceVerts_card]
  refine (card_biUnion_le_card_mul _ _ _ ?_).trans (by simpa only [Nat.mul_comm 27 r] using Nat.mul_le_mul_right r HH) 
  rintro ⟨a,b,c⟩ ht
  have hf := (mem_filter.mp hq).1
  have hsub := mem_physicalCompleteOffers.mp hf
  obtain ⟨ht,hab,hac,hbc⟩ := mem_filter.mp ht
  simp only [mem_product] at ht
  have H := degree_gate_triple_labelset_of_no_large N r G hG hN a b c
    (mem_range.mp (hsub ht.1)) (mem_range.mp (hsub ht.2.1)) (mem_range.mp (hsub ht.2.2)) hab hac hbc
  exact card_image_le.trans H.le

#print axioms degree_gate_k4_of_no_large_upper
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

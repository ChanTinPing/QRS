module

public import BookPrivateCavitySameMStaticTrueDegreeGateRadius
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_physical_ball_words (u v : ℕ) (s0 : Offer) (T : Finset Offer) (d : ℕ)
    (A : DegreeGateWord) :
    let s := degreeGateCoverStart u v s0
    let hS := degree_gate_tree_start u v s0
    let c := degreeGateLayers T s d
    let hc := degree_gate_tree_layers T s hS d
    (∃ e : Edge,∃ he : e∈c.graph,degreeGateResourceAddress c hc e he=A) ↔
      degreeGateAllowedWord T (canonicalEdge u v) none A ∧ A.length≤d := by
  intro s hS c hc
  have hRoot : (0,1)∈s.graph := hS.root_mem
  have hExt := degree_gate_layers_extends s T (Nat.zero_le d)
  have hφ : degreeGatePaintEdge c.φ (0,1)=canonicalEdge u v := by
    rw [hExt.edgeLabel (0,1) hRoot]
    rfl
  have hTyped : degreeGateTyped s T := by
    intro t ht
    have h0 : t∈(∅:Finset Offer) := ht
    simp at h0
  constructor
  · rintro ⟨e,he,rfl⟩
    refine ⟨?_,degree_gate_root_layers_address_bound u v s0 T d e he⟩
    rw [←hφ]
    exact degree_gate_address_allowed c hc T (degree_gate_layers_typed s T hTyped d) e he
  · rintro ⟨hA,hd⟩
    have hRootWord : degreeGateResourceAddress c hc (0,1) (hExt.sub _ hRoot)=[] :=
      degree_gate_resource_address_root c hc
    have hWord : degreeGateAllowedWord T (degreeGatePaintEdge c.φ (0,1))
        ((degreeGateResourceAddress c hc (0,1) (hExt.sub _ hRoot)).getLast?.map Prod.fst) A := by
      simpa only [hφ,hRootWord,List.getLast?_nil,Option.map_none] using hA
    obtain ⟨e,he,h⟩ := degree_gate_word_lift_layers T s hS hTyped A
      0 d (by simpa only [zero_add] using hd) (0,1) hRoot hWord
    refine ⟨e,he,?_⟩
    change degreeGateResourceAddress c hc e he=degreeGateResourceAddress c hc (0,1) (hExt.sub _ hRoot)++A at h
    simpa only [hRootWord,List.nil_append] using h

theorem degree_gate_offer_parent_radius (u v : ℕ) (s0 : Offer) (T : Finset Offer) (d : ℕ)
    (t : Offer) (ht : t∈(degreeGateLayers T (degreeGateCoverStart u v s0) d).roster) :
    let c := degreeGateLayers T (degreeGateCoverStart u v s0) d
    let h := degree_gate_tree_layers T _ (degree_gate_tree_start u v s0) d
    (degreeGateOfferAddress c h t ht).1.length<d := by
  intro c h
  let r : Edge := (t.a,t.c)
  have hR : r∈c.graph := (c.live t ht).2.2
  have hChild : degreeGateBirthChild t r := Or.inl rfl
  have hBound := degree_gate_root_layers_address_bound u v s0 T d r hR
  rw [degree_gate_birth_address_of_known c h t ht r hR hChild,List.length_append,List.length_singleton] at hBound
  exact hBound
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

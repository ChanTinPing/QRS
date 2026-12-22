module

public import BookPrivateCavitySameMStaticTrueDegreeGateReducedMass
public import BookPrivateCavitySameMStaticTrueDegreeGateInitialCompare
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_resident_edge_safe (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (T : Finset Offer) (τ : Offer) (hRoot : degreeGatePaintEdge s.φ (0,1)∉τ.edges)
    (e : Edge) (he : e∈degreeGateResidents s hs (degreeGateReducedTypes T τ)) :
    degreeGatePaintEdge s.φ e∉τ.edges := by
  obtain ⟨hG,hW⟩ := mem_filter.mp he
  have hG' := List.mem_toFinset.mp hG
  by_cases hR : e=(0,1)
  · exact hR.symm ▸ hRoot
  · let t := degreeGateBirthOf hs e hG' hR
    obtain ⟨ht,hC⟩ := degree_gate_birth_of_spec hs e hG' hR
    have hMail : (s.physical t,degreeGatePaintEdge s.φ e)∈degreeGateResourceCode s hs e := by
      rw [degreeGateResourceCode,dite_eq_left hG',degree_gate_birth_address_of_known s hs t ht e hG' hC]
      simp
    have hType : s.physical t∈degreeGateReducedTypes T τ := hW _ hMail
    have heT : e∈t.edges := by
      change degreeGateBirthChild t e at hC
      rcases hC with h|h
      · exact (congrArg (fun z=>z∈t.edges) h).mpr (by simp [Offer.edges])
      · exact (congrArg (fun z=>z∈t.edges) h).mpr (by simp [Offer.edges])
    have heProj := mem_image_of_mem (degreeGatePaintEdge s.φ) (List.mem_toFinset.mpr heT)
    rw [s.label t ht] at heProj
    intro hKill
    exact disjoint_left.mp (mem_filter.mp hType).2 heProj (List.mem_toFinset.mpr hKill)
theorem degree_gate_rank_mass_pruned_to_rebuilt (u v : ℕ) (s0 : Offer) (T : Finset Offer)
    (τ : Offer) (hτ : τ∈T) (hRoot : canonicalEdge u v∉τ.edges) {d k : ℕ} (hdk : d+1≤k) :
    let s := degreeGateCoverStart u v s0
    let u' := degreeGateLayers T s d
    let c := degreeGateLayers T s k
    let b := degreeGateLayers (degreeGateReducedTypes T τ) s d
    degreeGateRankMass u'.roster (degreeGateFiltered c.graph (degreeGateSameType c τ)).toFinset (0,1) (fun _=>true) =
      degreeGateRankMass b.roster b.graph.toFinset (0,1) (fun _=>true) := by
  intro s a c b
  let ha := degree_gate_tree_layers T s (degree_gate_tree_start u v s0) d
  let U := degreeGateReducedTypes T τ
  let G := degreeGateFiltered c.graph (degreeGateSameType c τ)
  have hExt : DegreeGateExtends a c := degree_gate_layers_extends s T (by omega)
  have hNext : DegreeGateExtends (degreeGateLayer T a) c := degree_gate_layers_extends s T hdk
  have hV : degreeGateResidents a ha U⊆G.toFinset := by
    intro e he
    have hE : e∈a.graph := List.mem_toFinset.mp (mem_filter.mp he).1
    apply List.mem_toFinset.mpr
    apply degree_gate_pruned_edge_forward c τ e (hExt.sub e hE)
    rw [hExt.edgeLabel e hE]
    exact degree_gate_resident_edge_safe a ha T τ
      (degree_gate_truncated_root_physical u v s0 T d ▸ hRoot) e he
  have hInactive : ∀ t∈a.roster,a.physical t∉U → ¬t.edges.toFinset⊆G.toFinset := by
    intro t ht hType hIn
    have hFull : ∀ e∈t.edges,degreeGateFullAt c τ e := by
      intro e he
      have hE := eligible_iff_edges.mp (a.live t ht) e he
      exact hNext.full e ((degree_gate_layer_extends T a).sub e hE) τ (degree_gate_layer_full T a e hE τ hτ)
    have hC := hExt.roster_sub ht
    have hSafe := (degree_gate_pruned_offer_iff c τ t hC hFull).mp ((degree_gate_set_eligible G t).mp hIn)
    rw [hExt.tag_eq t ht] at hSafe
    have hTyping : degreeGateTyped s T := by
      intro t' ht'
      have hh : t'∈(∅:Finset Offer) := ht'
      simp at hh
    exact hType (mem_filter.mpr ⟨degree_gate_layers_typed s T hTyping d t ht,hSafe⟩)
  exact (degree_gate_rank_reduce_component a ha U G.toFinset hV hInactive).trans
    (degree_gate_reduced_rank_mass u v s0 T U (fun _ h=>(mem_filter.mp h).1) d)
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

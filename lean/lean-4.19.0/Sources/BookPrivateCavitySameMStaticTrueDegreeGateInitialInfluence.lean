module

public import BookPrivateCavitySameMStaticTrueDegreeGateLimit
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Initial resources may be different: besides mask changes, a path
can start at a candidate testing an initially changed resource. No
independence of these initial deletions is assumed. -/
theorem degree_gate_initial_influence
    (l r : Offer→Bool) (A : List Offer) (G H : Finset Edge) (e : Edge)
    (h : ¬(e∈degreeGateSetScan l A G ↔ e∈degreeGateSetScan r A H)) :
    (¬(e∈G↔e∈H)) ∨ ∃ t,e∈t.edges ∧
      DegreeGateInfluence (fun t=>l t≠r t ∨ ∃ f∈t.edges,¬(f∈G↔f∈H)) A t := by
  induction A using List.reverseRecOn generalizing e with
  | nil => exact Or.inl h
  | append_singleton A t ih =>
    rw [degree_gate_scan_append,degree_gate_scan_append] at h
    by_cases hOld : e∈degreeGateSetScan l A G ↔ e∈degreeGateSetScan r A H
    · obtain ⟨he,hD|⟨u,hu,hU⟩⟩ := degree_gate_step_new_difference l r _ _ t e hOld h
      · exact Or.inr ⟨t,he,.start (Or.inl hD)⟩
      · rcases ih u hU with hInit|⟨j,hju,hj⟩
        · exact Or.inr ⟨t,he,.start (Or.inr ⟨u,hu,hInit⟩)⟩
        · exact Or.inr ⟨t,he,.relay hj ⟨u,hju,hu⟩⟩
    · rcases ih e hOld with hInit|⟨j,hje,hj⟩
      · exact Or.inl hInit
      · exact Or.inr ⟨j,hje,.skip hj⟩

theorem degree_gate_initial_scan_depth_disagreement (s : DegreeGateCoverChart) (T : Finset Offer)
    (hs : degreeGateTyped s T) (j d : ℕ) (G H : Finset Edge) (e : Edge) (he : e∈s.graph)
    (A : List Offer) (hA : ∀ t∈A,t∈(degreeGateLayers T s j).roster) (l r : Offer→Bool)
    (hAgree : ∀ u∈(degreeGateLayers T s d).roster,l u=r u)
    (hInit : ∀ u∈(degreeGateLayers T s d).graph,u∈G↔u∈H)
    (h : ¬(e∈degreeGateSetScan l A G ↔ e∈degreeGateSetScan r A H)) :
    ∃ P : List Offer,P.Sublist A ∧ P.IsChain degreeGateShare ∧
      d<P.length ∧ ∃ t∈P.getLast?,e∈t.edges := by
  have hRoot : e∈(degreeGateLayers T s d).graph := (degree_gate_layers_extends s T (Nat.zero_le d)).sub e he
  rcases degree_gate_initial_influence l r A G H e h with hB|⟨u,hu,hU⟩
  · exact False.elim (hB (hInit e hRoot))
  · obtain ⟨P,hSub,hChain,⟨x,hx,hB⟩,hLast⟩ := degree_gate_influence_path hU
    refine ⟨P,hSub,hChain,?_,u,by simp [hLast],hu⟩
    by_contra hP
    have hX := degree_gate_path_head_layer s T hs j P e he (fun t ht=>hA t (hSub.subset ht))
      hChain ⟨u,by simp [hLast],hu⟩ x hx
    have hXd := (degree_gate_layers_extends s T (show P.length≤d by omega)).roster_sub hX
    rcases hB with hm|⟨f,hf,hn⟩
    · exact hm (hAgree x hXd)
    · exact hn (hInit f (eligible_iff_edges.mp ((degreeGateLayers T s d).live x hXd) f hf))
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

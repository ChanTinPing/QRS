module

public import BookPrivateCavitySameMStaticTrueDegreeGateInfiniteGenerator
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem degree_gate_offer_card (t : Offer) : t.edges.toFinset.card=3 := by
  have h1 : (t.a,t.b)≠(t.b,t.c) := fun h=>t.ab.ne (congrArg Prod.fst h)
  have h2 : (t.a,t.b)≠(t.a,t.c) := fun h=>t.bc.ne (congrArg Prod.snd h)
  have h3 : (t.b,t.c)≠(t.a,t.c) := fun h=>t.ab.ne.symm (congrArg Prod.fst h)
  simp [Offer.edges,h1,h2,h3,card_insert_of_not_mem]

theorem degree_gate_local_edge_bijective (s : DegreeGateCoverChart) (t : Offer) (ht : t∈s.roster) :
    Set.BijOn (degreeGatePaintEdge s.φ) ↑t.edges.toFinset ↑(s.physical t).edges.toFinset := by
  have h := s.label t ht
  refine ⟨?_,?_,?_⟩
  · intro e he
    rw [←h]
    exact mem_image_of_mem _ he
  · apply (card_image_iff.mp ?_)
    rw [h,degree_gate_offer_card,degree_gate_offer_card]
  · intro e he
    rw [←h] at he
    obtain ⟨r,hr,heq⟩ := mem_image.mp he
    exact ⟨r,hr,heq⟩

/-- A specified real type incident to a locally completed synthetic
resource has exactly one lift at that resource. Within that lift,
each of the three real edges names exactly one synthetic resource. -/
theorem degree_gate_local_type_unique (s : DegreeGateCoverChart) (t : Offer) (e : Edge)
    (hFull : degreeGateFullAt s t e) (hInc : degreeGatePaintEdge s.φ e∈t.edges) :
    ∃! u : Offer,u∈s.roster ∧ s.physical u=t ∧ e∈u.edges := by
  obtain ⟨u,hu,ht,he⟩ := hFull hInc
  exact ⟨u,⟨hu,ht,he⟩,fun v ⟨hv,ht',he'⟩=>
    s.localUnique v hv u hu (ht'.trans ht.symm) ⟨e,he',he⟩⟩

theorem degree_gate_local_edge_unique (s : DegreeGateCoverChart) (u : Offer) (hu : u∈s.roster)
    (e : Edge) (he : e∈(s.physical u).edges) :
    ∃! r : Edge,r∈u.edges ∧ degreeGatePaintEdge s.φ r=e := by
  have h := degree_gate_local_edge_bijective s u hu
  obtain ⟨r,hr,heq⟩ := h.2.2 (List.mem_toFinset.mpr he)
  exact ⟨r,⟨List.mem_toFinset.mp hr,heq⟩,
    fun q ⟨hq,heq'⟩=>h.2.1 (List.mem_toFinset.mpr hq) hr (heq'.trans heq.symm)⟩

/-- At a completed old resource, deleting a synchronized physical
type leaves exactly the physical adjacency roster avoiding its
three resources. This is the local path-lifting input for comparing
the pruned root component to a newly built physical cover. -/
theorem degree_gate_local_pruned_type_unique (s : DegreeGateCoverChart) (t τ : Offer) (e : Edge)
    (hFull : degreeGateFullAt s t e) (hInc : degreeGatePaintEdge s.φ e∈t.edges)
    (hSurv : Disjoint t.edges.toFinset τ.edges.toFinset) :
    ∃! u : Offer,u∈s.roster ∧ s.physical u=t ∧ e∈u.edges ∧
      Eligible (degreeGateFiltered s.graph (degreeGateSameType s τ)) u := by
  obtain ⟨u,⟨hu,ht,he⟩,hUnique⟩ := degree_gate_local_type_unique s t e hFull hInc
  refine ⟨u,⟨hu,ht,he,?_⟩,fun v ⟨hv,ht',he',_⟩=>hUnique v ⟨hv,ht',he'⟩⟩
  apply eligible_iff_edges.mpr
  intro r hr
  apply degree_gate_pruned_edge_forward s τ r (eligible_iff_edges.mp (s.live u hu) r hr)
  intro hKill
  have hM := mem_image_of_mem (degreeGatePaintEdge s.φ) (List.mem_toFinset.mpr hr)
  rw [s.label u hu,ht] at hM
  exact disjoint_left.mp hSurv hM (List.mem_toFinset.mpr hKill)
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import BookPrivateCavitySameMStaticTrueDegreeGateInfluencePath
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators Classical
noncomputable section

def degreeGateIncidence (s : DegreeGateCoverChart) (e : Edge) : Finset Offer :=
  s.roster.filter fun t=>e∈t.edges

theorem degree_gate_incidence_bound (s : DegreeGateCoverChart) (T : Finset Offer)
    (hl : ∀ t∈s.roster,s.physical t∈T) (e : Edge) :
    (degreeGateIncidence s e).card≤T.card := by
  have hInj : Set.InjOn s.physical ↑(degreeGateIncidence s e) := by
    intro t ht u hu heq
    obtain ⟨ht',hte⟩ := mem_filter.mp ht
    obtain ⟨hu',hue⟩ := mem_filter.mp hu
    exact s.localUnique t ht' u hu' heq ⟨e,hte,hue⟩
  have hSub : (degreeGateIncidence s e).image s.physical⊆T := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    exact hl u (mem_filter.mp hu).1
  rw [←card_image_of_injOn hInj]
  exact card_le_card hSub

def degreeGateNeighbours (s : DegreeGateCoverChart) (u : Offer) : Finset Offer :=
  u.edges.toFinset.biUnion (degreeGateIncidence s)

theorem degree_gate_neighbours_iff (s : DegreeGateCoverChart) (u v : Offer) :
    v∈degreeGateNeighbours s u ↔ v∈s.roster ∧ degreeGateShare u v := by
  unfold degreeGateNeighbours degreeGateShare
  constructor
  · intro h
    obtain ⟨e,heu,hv⟩ := mem_biUnion.mp h
    obtain ⟨hv',hev⟩ := mem_filter.mp hv
    exact ⟨hv',e,List.mem_toFinset.mp heu,hev⟩
  · rintro ⟨hv,e,heu,hev⟩
    exact mem_biUnion.mpr ⟨e,List.mem_toFinset.mpr heu,mem_filter.mpr ⟨hv,hev⟩⟩

theorem degree_gate_neighbours_bound (s : DegreeGateCoverChart) (T : Finset Offer)
    (hl : ∀ t∈s.roster,s.physical t∈T) (u : Offer) :
    (degreeGateNeighbours s u).card≤3*T.card := by
  have hCard : u.edges.toFinset.card≤3 := by
    have h := List.toFinset_card_le u.edges
    simpa [Offer.edges] using h
  calc
    _ ≤ ∑ e∈u.edges.toFinset,(degreeGateIncidence s e).card := card_biUnion_le
    _ ≤ ∑ _e∈u.edges.toFinset,T.card := sum_le_sum (fun e _=>degree_gate_incidence_bound s T hl e)
    _ = u.edges.toFinset.card*T.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hCard

/-- Once a resource has been completed against the base type roster,
no later lift sharing that resource can appear. A path out of a depth
truncation must therefore traverse its successive boundary layers. -/
theorem degree_gate_completed_resource_no_new {s u : DegreeGateCoverChart}
    (hu : DegreeGateExtends s u) (T : Finset Offer) (e : Edge)
    (hFull : ∀ t∈T,degreeGateFullAt s t e) (he : e∈s.graph)
    (t : Offer) (ht : t∈u.roster) (hType : u.physical t∈T) (hInc : e∈t.edges) :
    t∈s.roster := by
  have hs : degreeGatePaintEdge s.φ e∈(u.physical t).edges := by
    have hM : degreeGatePaintEdge u.φ e∈ t.edges.toFinset.image (degreeGatePaintEdge u.φ) :=
      mem_image_of_mem _ (List.mem_toFinset.mpr hInc)
    rw [u.label t ht,hu.edgeLabel e he] at hM
    exact List.mem_toFinset.mp hM
  obtain ⟨a,ha,hEq,hAInc⟩ := hFull (u.physical t) hType hs
  have hTypeEq : u.physical a=u.physical t := (hu.tag_eq a ha).trans hEq
  have hSame := u.localUnique a (hu.roster_sub ha) t ht hTypeEq ⟨e,hAInc,hInc⟩
  exact hSame ▸ ha
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

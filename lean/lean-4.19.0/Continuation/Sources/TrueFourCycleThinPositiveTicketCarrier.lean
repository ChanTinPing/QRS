module

public import TrueFourCycleThinCommonPortBinding
public import TrueFourCycleThinActualPortCount
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

abbrev OffThinActualTrunk (N : ℕ) (G : Graph) (e : Edge) (k : ℕ) :=
  ↥(offThinCleanTrunkRoster (liveProposals (physicalCompleteOffers N) G) k e {e.1,e.2})

def offThinTrunkPorts (N : ℕ) (G : Graph) (e : Edge) (k : ℕ)
    (c : OffThinActualTrunk N G e k) : Finset (ℕ×ℕ×ℕ) :=
  let f := degreeGateWordEnd e c.val.1
  offThinPositivePortRoster f.1 f.2 (degreeGateThird f c.val.2)

theorem off_thin_actual_trunk_terminal (N : ℕ) (G : Graph) (e : Edge) (k : ℕ)
    (c : OffThinActualTrunk N G e k) :
    c.val.2∈liveProposals (physicalCompleteOffers N) G ∧ degreeGateWordEnd e c.val.1∈c.val.2.edges := by
  obtain ⟨_,_,_,hFinal⟩ := (off_thin_clean_trunk_roster_spec _ c.val.1 k e {e.1,e.2} none c.val.2
    (by intro _ h; exact h) (by simp)).mp c.property
  exact ⟨(Finset.mem_filter.mp hFinal).1,(Finset.mem_filter.mp hFinal).2.1⟩

theorem off_thin_trunk_ports_card (N : ℕ) (G : Graph) (e : Edge) (k : ℕ)
    (c : OffThinActualTrunk N G e k) : (offThinTrunkPorts N G e k c).card=6 :=
  (off_thin_actual_positive_port_card c.val.2 (degreeGateWordEnd e c.val.1)
    (off_thin_actual_trunk_terminal N G e k c).2).1

structure OffThinPhysicalPort (G : Graph) where
  x : GraphVertex G
  s : effectivePhysicalSpoke G x
  t : effectivePhysicalSpoke G x

private theorem off_thin_graph_anchor_of_edge (G : Graph) (x s : ℕ) (h : edge x s∈G.toFinset) :
    x∈graphEndpoints G := by
  rcases le_total x s with h₁|h₁
  · have hx := (graphLeft G ⟨edge x s,h⟩).property
    simpa [graphLeft,edge_of_le h₁] using hx
  · have hx := (graphRight G ⟨edge x s,h⟩).property
    simpa [graphRight,edge_comm x s,edge_of_le h₁] using hx

def offThinTrunkPhysicalPort (N : ℕ) (G : Graph) (e : Edge) (k : ℕ)
    (hSort : ∀ f∈G.toFinset,f.1<f.2)
    (c : OffThinActualTrunk N G e k) (p : ↥(offThinTrunkPorts N G e k c)) :
    OffThinPhysicalPort G := by
  have hTerminal := off_thin_actual_trunk_terminal N G e k c
  have hLive := hTerminal.1
  have hE := hTerminal.2
  have hPort := ((off_thin_actual_positive_port_card _ _ hE).2 _ _ _).mp p.property
  have hL := hPort.1
  have hR := hPort.2
  have hGood := (Finset.mem_filter.mp hLive).2
  have hGL := List.mem_toFinset.mpr ((eligible_iff_edges.mp hGood) _
    (List.mem_toFinset.mp (Finset.mem_erase.mp hL).2))
  have hGR := List.mem_toFinset.mpr ((eligible_iff_edges.mp hGood) _
    (List.mem_toFinset.mp (Finset.mem_erase.mp hR).2))
  let x : GraphVertex G := ⟨p.val.1,off_thin_graph_anchor_of_edge G _ _ hGL⟩
  have hNe (z : ℕ) (h : edge x.val z∈G.toFinset) : z≠x.val := by
    intro hZ
    subst z
    have H := hSort (edge x.val x.val) h
    simp [edge] at H
  let E := offFreshSpokeNeighborEquiv G x hSort
  exact ⟨x,E.symm ⟨p.val.2.1,hNe _ hGL,hGL⟩,E.symm ⟨p.val.2.2,hNe _ hGR,hGR⟩⟩

theorem off_thin_trunk_physical_port_labels (N : ℕ) (G : Graph) (e : Edge) (k : ℕ)
    (hSort : ∀ f∈G.toFinset,f.1<f.2)
    (c : OffThinActualTrunk N G e k) (p : ↥(offThinTrunkPorts N G e k c)) :
    let A := offThinTrunkPhysicalPort N G e k hSort c p
    A.x.val=p.val.1 ∧ offThinSpokeLabel G A.x hSort A.s=p.val.2.1 ∧
      offThinSpokeLabel G A.x hSort A.t=p.val.2.2 := by
  unfold offThinTrunkPhysicalPort offThinSpokeLabel
  dsimp only
  simp

def offThinActualTrunkBan {N : ℕ} {G : Graph} {e : Edge} {k : ℕ}
    (c : OffThinActualTrunk N G e k) : Finset ℕ :=
  offThinTrunkFootprint e c.val.1∪faceVerts c.val.2

theorem off_thin_actual_trunk_ban_card
    {N : ℕ} {G : Graph} {e : Edge} {k : ℕ} (he : e.1≠e.2)
    (c : OffThinActualTrunk N G e k) :
    (offThinActualTrunkBan c).card=3+k := by
  obtain ⟨hD,hAllow,hC,hFinal⟩ := (off_thin_clean_trunk_roster_spec _ c.val.1 k e {e.1,e.2}
    none c.val.2 (by intro _ h; exact h) (by simp)).mp c.property
  obtain ⟨_,hE,hNew⟩ := Finset.mem_filter.mp hFinal
  change degreeGateThird (degreeGateWordEnd e c.val.1) c.val.2 ∉
    offThinTrunkFootprint e c.val.1 at hNew
  have hF := (off_thin_prefix_enrol (degreeGateWordEnd e c.val.1) (degreeGateWordEnd e c.val.1)
    (offThinTrunkFootprint e c.val.1) c.val.2 hE hE
    (off_thin_allowed_end_subset_footprint _ _ _ none hAllow)).1
  have hCardRoot : ({e.1,e.2}:Finset ℕ).card=2 := by
    rw [Finset.card_insert_of_not_mem (by simpa using he),Finset.card_singleton]
  change (offThinTrunkFootprint e c.val.1).card=({e.1,e.2}:Finset ℕ).card+k at hC
  rw [offThinActualTrunkBan,hF,Finset.card_insert_of_not_mem hNew,hC,hCardRoot]
  omega

def offThinTrunkPortRims (N : ℕ) (G : Graph) (e : Edge) (k m : ℕ)
    (hSort : ∀ f∈G.toFinset,f.1<f.2)
    (c : OffThinActualTrunk N G e k) (p : ↥(offThinTrunkPorts N G e k c)) : Finset (List ℕ) :=
  let A := offThinTrunkPhysicalPort N G e k hSort c p
  offThinPhysicalRimListRoster G A.x hSort m A.s A.t (offThinActualTrunkBan c)

/-- The one real marked-tip row of an actual counted tape. The last
coordinate is the right start. It belongs to the old trunk footprint
and is already banned from the new tip set. -/
def offThinTrunkRimFreshTips {N : ℕ} {G : Graph} {e : Edge} {k : ℕ}
    (c : OffThinActualTrunk N G e k) (x s a : ℕ) (R : List ℕ) : Finset Offer :=
  let y := ((s::R)[a]?).getD s
  let f := edge x y
  let F := offThinActualTrunkBan c∪R.dropLast.toFinset
  (offFreshIncidentOffers (liveProposals (physicalCompleteOffers N) G) f.1 f.2).filter
    (fun τ=>degreeGateThird (canonicalEdge f.1 f.2) τ∉F)

/-- The independent product carrier on the same live host. None of
its members is defined by filtering the original marked bank. -/
abbrev OffThinPositiveFreshTickets (N : ℕ) (G : Graph) (e : Edge) (k a b : ℕ)
    (hSort : ∀ f∈G.toFinset,f.1<f.2) :=
  Σ c : OffThinActualTrunk N G e k, Σ p : ↥(offThinTrunkPorts N G e k c),
    Σ R : ↥(offThinTrunkPortRims N G e k (a+b) hSort c p),
      ↥(offThinTrunkRimFreshTips c p.val.1 p.val.2.1 a R.val)

theorem off_thin_positive_fresh_ticket_card (N : ℕ) (G : Graph) (e : Edge) (k a b : ℕ)
    (hSort : ∀ f∈G.toFinset,f.1<f.2) :
    Fintype.card (OffThinPositiveFreshTickets N G e k a b hSort)=
      ∑ c : OffThinActualTrunk N G e k,∑ p : ↥(offThinTrunkPorts N G e k c),
        ∑ R : ↥(offThinTrunkPortRims N G e k (a+b) hSort c p),
          (offThinTrunkRimFreshTips c p.val.1 p.val.2.1 a R.val).card := by
  simp only [OffThinPositiveFreshTickets,Fintype.card_sigma,Fintype.card_coe]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

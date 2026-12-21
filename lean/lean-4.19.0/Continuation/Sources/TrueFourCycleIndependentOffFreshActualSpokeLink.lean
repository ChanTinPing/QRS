module

public import TrueFourCycleIndependentOffFreshActualEndpointRelative
public import TrueFourCycleEffectivePhysicalStarCompression
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical BigOperators Matrix
noncomputable section

abbrev OffFreshPhysicalNeighbor (G : Graph) (u : GraphVertex G) :=
  {v : ℕ // v≠u.1 ∧ edge u.1 v∈G.toFinset}

/-- The spectral link matrix's carrier is exactly the physical
neighbor set. In particular the denominator D_x is the number of
vertices in the frozen link, not the number of oriented endpoints
or the total number of graph edges. -/
def offFreshSpokeNeighborEquiv (G : Graph) (u : GraphVertex G)
    (hSort : ∀ e∈G.toFinset,e.1<e.2) :
    effectivePhysicalSpoke G u ≃ OffFreshPhysicalNeighbor G u where
  toFun e := ⟨offEndpoint u.1 e.1.1,
    (star_edge_offEndpoint u.1 e.1.1 (hSort e.1.1 e.1.2) e.2).2,
    (star_edge_offEndpoint u.1 e.1.1 (hSort e.1.1 e.1.2) e.2).1.symm ▸ e.1.2⟩
  invFun v := ⟨⟨edge u.1 v.1,v.2.2⟩,spoke_endpoint u.1 v.1⟩
  left_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    exact (star_edge_offEndpoint u.1 e.1.1 (hSort e.1.1 e.1.2) e.2).1
  right_inv v := by
    apply Subtype.ext
    exact offEndpoint_of_spoke u.1 v.1 v.2.1.symm

def offFreshSpokePhysicalLink (G : Graph) (u : GraphVertex G)
    (e f : effectivePhysicalSpoke G u) : Prop :=
  offEndpoint u.1 e.1.1≠offEndpoint u.1 f.1.1 ∧
    edge (offEndpoint u.1 e.1.1) (offEndpoint u.1 f.1.1)∈G.toFinset

theorem off_fresh_spoke_link_is_live_neighbor_link (G : Graph) (u : GraphVertex G)
    (hSort : ∀ e∈G.toFinset,e.1<e.2) (e f : effectivePhysicalSpoke G u) :
    offFreshSpokePhysicalLink G u e f ↔
      offFreshPhysicalLink G u.1 (offFreshSpokeNeighborEquiv G u hSort e).1
        (offFreshSpokeNeighborEquiv G u hSort f).1 := by
  let E := offFreshSpokeNeighborEquiv G u hSort
  change ((E e).1≠(E f).1 ∧ edge (E e).1 (E f).1∈G.toFinset) ↔ _
  constructor
  · rintro ⟨hne,hrim⟩
    exact ⟨hne,(E e).2.1,(E f).2.1,(E e).2.2,(E f).2.2,hrim⟩
  · rintro ⟨hne,_,_,_,_,hrim⟩
    exact ⟨hne,hrim⟩

theorem off_fresh_normalized_spoke_link_eq (G : Graph) (u : GraphVertex G) (h : ℝ) :
    offFreshNormalizedLink (offFreshSpokePhysicalLink G u) h=effectivePhysicalLink G u h := by
  ext e f
  by_cases hL : offFreshSpokePhysicalLink G u e f <;>
    simp [offFreshNormalizedLink,effectivePhysicalLink,offFreshSpokePhysicalLink] at hL ⊢

#print axioms offFreshSpokeNeighborEquiv
#print axioms off_fresh_normalized_spoke_link_eq
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

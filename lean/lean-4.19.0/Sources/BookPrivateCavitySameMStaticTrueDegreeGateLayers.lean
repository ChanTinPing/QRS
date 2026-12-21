module

public import BookPrivateCavitySameMStaticTrueDegreeGateBounded
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def degreeGateTyped (s : DegreeGateCoverChart) (T : Finset Offer) : Prop :=
  ∀ t∈s.roster,s.physical t∈T

theorem degree_gate_birth_typed (s : DegreeGateCoverChart) (T : Finset Offer)
    (hs : degreeGateTyped s T) (e : Edge) (he : e∈s.graph)
    (w : ℕ) (t : Offer) (ht : t∈T)
    (hLabel : (degreeGateSyntheticOffer s e he).edges.toFinset.image
      (degreeGatePaintEdge (Function.update s.φ s.next w))=t.edges.toFinset)
    (hUnused : ∀ u∈s.roster,e∈u.edges → s.physical u≠t) :
    degreeGateTyped (degreeGateCoverBirth s e he w t hLabel hUnused) T := by
  classical
  intro u hu
  rcases mem_insert.mp hu with h|h
  · subst u
    change (Function.update s.physical (degreeGateSyntheticOffer s e he) t
      (degreeGateSyntheticOffer s e he))∈T
    simpa only [Function.update_self] using ht
  · exact ((degree_gate_birth_extends s e he w t hLabel hUnused).tag_eq u h).symm ▸ hs u h

theorem degree_gate_ensure_typed (s : DegreeGateCoverChart) (T : Finset Offer)
    (hs : degreeGateTyped s T) (e : Edge) (t : Offer) (ht : t∈T) :
    degreeGateTyped (degreeGateEnsure s e t) T := by
  unfold degreeGateEnsure
  split
  · split
    · split
      · exact degree_gate_birth_typed s T hs e _ _ t ht _ _
      · exact hs
    · exact hs
  · exact hs

theorem degree_gate_fill_typed (A : List (Edge×Offer)) (s : DegreeGateCoverChart) (T : Finset Offer)
    (hs : degreeGateTyped s T) (hA : ∀ t∈A,t.2∈T) :
    degreeGateTyped (degreeGateFill A s) T := by
  induction A generalizing s with
  | nil => exact hs
  | cons t A ih =>
    exact ih _ (degree_gate_ensure_typed s T hs t.1 t.2 (hA t (by simp))) (fun u hu=>hA u (by simp [hu]))

theorem degree_gate_layer_typed (s : DegreeGateCoverChart) (T : Finset Offer)
    (hs : degreeGateTyped s T) : degreeGateTyped (degreeGateLayer T s) T := by
  apply degree_gate_fill_typed _ s T hs
  intro u hu
  obtain ⟨e,_,hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
  exact mem_toList.mp ht

def degreeGateLayers (T : Finset Offer) (s : DegreeGateCoverChart) : ℕ→DegreeGateCoverChart
  | 0=>s
  | k+1=>degreeGateLayer T (degreeGateLayers T s k)

theorem degree_gate_layers_typed (s : DegreeGateCoverChart) (T : Finset Offer)
    (hs : degreeGateTyped s T) (k : ℕ) : degreeGateTyped (degreeGateLayers T s k) T := by
  induction k with
  | zero => exact hs
  | succ k ih => exact degree_gate_layer_typed _ T ih

theorem degree_gate_layers_extends (s : DegreeGateCoverChart) (T : Finset Offer)
    {i j : ℕ} (h : i≤j) :
    DegreeGateExtends (degreeGateLayers T s i) (degreeGateLayers T s j) := by
  induction h with
  | refl => exact DegreeGateExtends.refl _
  | step h ih => exact ih.trans (degree_gate_layer_extends T _)

theorem degree_gate_layer_earliest (s : DegreeGateCoverChart) (T : Finset Offer)
    (hs : degreeGateTyped s T) {i j : ℕ} {r : Edge} (hr : r∈(degreeGateLayers T s i).graph)
    {u : Offer} (hu : u∈(degreeGateLayers T s j).roster) (hInc : r∈u.edges) :
    u∈(degreeGateLayers T s (i+1)).roster := by
  by_cases h : j ≤ i+1
  · exact (degree_gate_layers_extends s T h).roster_sub hu
  · have hLe : i+1 ≤ j := by omega
    have hG := degree_gate_layer_extends T (degreeGateLayers T s i)
    have hExt := degree_gate_layers_extends s T hLe
    exact degree_gate_completed_resource_no_new hExt T r
      (fun t ht=>degree_gate_layer_full T (degreeGateLayers T s i) r hr t ht)
      (hG.sub r hr) u hu (degree_gate_layers_typed s T hs j u hu) hInc

theorem degree_gate_layer_neighbour_earliest (s : DegreeGateCoverChart) (T : Finset Offer)
    (hs : degreeGateTyped s T) {i j : ℕ} {t u : Offer}
    (ht : t∈(degreeGateLayers T s i).roster)
    (hu : u∈(degreeGateLayers T s j).roster) (hShare : degreeGateShare u t) :
    u∈(degreeGateLayers T s (i+1)).roster := by
  obtain ⟨r,hru,hrt⟩ := hShare
  exact degree_gate_layer_earliest s T hs
    (eligible_iff_edges.mp ((degreeGateLayers T s i).live t ht) r hrt) hu hru
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

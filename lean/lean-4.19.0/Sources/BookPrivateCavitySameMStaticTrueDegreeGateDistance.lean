module

public import BookPrivateCavitySameMStaticTrueDegreeGateLayers
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem degree_gate_path_head_layer (s : DegreeGateCoverChart) (T : Finset Offer)
    (hs : degreeGateTyped s T) (j : ℕ) (P : List Offer) (e : Edge) (he : e∈s.graph)
    (hP : ∀ t∈P,t∈(degreeGateLayers T s j).roster)
    (hChain : P.Chain' degreeGateShare) (hLast : ∃ t∈P.getLast?,e∈t.edges) :
    ∀ u∈P.head?,u∈(degreeGateLayers T s P.length).roster := by
  induction P with
  | nil => simp at hLast
  | cons f P ih =>
    intro u hu
    have heu : f=u := by simpa using hu
    subst u
    cases P with
    | nil =>
      obtain ⟨t,ht,hInc⟩ := hLast
      have hEq : f=t := by simpa using ht
      subst t
      exact degree_gate_layer_earliest s T hs (i:=0) he (hP f (by simp)) hInc
    | cons t P =>
      have hTail := hChain.tail
      have hTP (r : Offer) (hr : r∈t::P) := hP r (List.mem_cons_of_mem _ hr)
      have ht := ih hTP hTail (by simpa using hLast) t (by simp)
      have hS := hChain.rel_head
      exact degree_gate_layer_neighbour_earliest s T hs ht (hP f (by simp)) hS

/-- A genuine depth-r disagreement must traverse more than r offers.
This uses the absence of shortcuts across the completed layers, not
just the total number of synthetic candidates in the finite cover. -/
theorem degree_gate_scan_depth_disagreement (s : DegreeGateCoverChart) (T : Finset Offer)
    (hs : degreeGateTyped s T) (j d : ℕ) (G : Finset Edge) (e : Edge) (he : e∈s.graph)
    (A : List Offer) (hA : ∀ t∈A,t∈(degreeGateLayers T s j).roster) (l r : Offer→Bool)
    (hAgree : ∀ u∈(degreeGateLayers T s d).roster,l u=r u)
    (h : ¬(e∈degreeGateSetScan l A G ↔ e∈degreeGateSetScan r A G)) :
    ∃ P : List Offer,P.Sublist A ∧ P.Chain' degreeGateShare ∧
      d<P.length ∧ ∃ t∈P.getLast?,e∈t.edges := by
  obtain ⟨P,hSub,hChain,⟨f,hH,hMismatch⟩,hLast⟩ := degree_gate_scan_difference_path l r A G e h
  refine ⟨P,hSub,hChain,?_,hLast⟩
  by_contra hp
  have hl := degree_gate_path_head_layer s T hs j P e he
    (fun t ht=>hA t (hSub.subset ht)) hChain hLast f hH
  have hD : P.length≤d := by omega
  exact hMismatch (hAgree f ((degree_gate_layers_extends s T hD).roster_sub hl))
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

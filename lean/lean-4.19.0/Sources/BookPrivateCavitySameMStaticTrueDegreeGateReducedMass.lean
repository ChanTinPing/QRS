module

public import BookPrivateCavitySameMStaticTrueDegreeGateReducedImage
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_rank_reduce_component (s : DegreeGateCoverChart)
    (hs : DegreeGateTreeChart s) (U : Finset Offer) (G : Finset Edge)
    (hV : degreeGateResidents s hs U⊆G)
    (hInactive : ∀ t∈s.roster,s.physical t∉U → ¬t.edges.toFinset⊆G) :
    degreeGateRankMass s.roster G (0,1) (fun _=>true)=
    degreeGateRankMass (degreeGateResidentOffers s hs U) (degreeGateResidents s hs U) (0,1) (fun _=>true) := by
  let p (t : Offer) := decide (s.physical t∈U)
  let q (t : Offer) := decide (degreeGateBirthParent t∈degreeGateResidents s hs U)
  rw [degree_gate_rank_mass_inactive s.roster G (0,1) p
    (fun t ht h=>hInactive t ht (by simpa [p] using h))]
  rw [degree_gate_rank_mass_disjoint _ G _ (0,1) (degree_gate_resident_root s hs U) q hV]
  · congr 1
    ext t
    simp [degreeGateResidentOffers,p,q,and_assoc]
  · intro t ht
    obtain ⟨ht',hp⟩ := mem_filter.mp ht
    have hType : s.physical t∈U := by simpa [p] using hp
    by_cases hPar : degreeGateBirthParent t∈degreeGateResidents s hs U
    · simp only [q,ite_eq_left (decide_eq_true hPar)]
      intro e he
      exact (degree_gate_resident_incidence s hs U t ht' hType e (List.mem_toFinset.mp he)).mpr hPar
    · simp only [q,decide_eq_true_eq,ite_eq_right hPar]
      exact disjoint_left.mpr fun e he hV' =>
        hPar ((degree_gate_resident_incidence s hs U t ht' hType e (List.mem_toFinset.mp he)).mp hV')

theorem degree_gate_truncated_root_physical (u v : ℕ) (s0 : Offer) (T : Finset Offer) (d : ℕ) :
    degreeGatePaintEdge (degreeGateLayers T (degreeGateCoverStart u v s0) d).φ (0,1) =
      canonicalEdge u v := by
  rw [(degree_gate_layers_extends (degreeGateCoverStart u v s0) T (Nat.zero_le d)).edgeLabel (0,1)
    (degree_gate_tree_start u v s0).root_mem]
  rfl

theorem degree_gate_reduced_rank_mass (u v : ℕ) (s0 : Offer) (T U : Finset Offer)
    (hUT : U⊆T) (d : ℕ) :
    let c := degreeGateLayers T (degreeGateCoverStart u v s0) d
    let hc := degree_gate_tree_layers T _ (degree_gate_tree_start u v s0) d
    let b := degreeGateLayers U (degreeGateCoverStart u v s0) d
    degreeGateRankMass (degreeGateResidentOffers c hc U) (degreeGateResidents c hc U) (0,1) (fun _=>true) =
      degreeGateRankMass b.roster b.graph.toFinset (0,1) (fun _=>true) := by
  intro c hc b
  let hb := degree_gate_tree_layers U (degreeGateCoverStart u v s0) (degree_gate_tree_start u v s0) d
  have h1 := degree_gate_rank_word_transport c hc (degreeGateResidentOffers c hc U)
      (fun _ h=>(mem_filter.mp h).1) (degreeGateResidents c hc U) (fun _ h=>(mem_filter.mp h).1) _ hc.root_mem
  have h2 := degree_gate_rank_word_transport b hb b.roster (fun _ h=>h) b.graph.toFinset (fun _ h=>h) _ hb.root_mem
  rw [h1,h2]
  have hE := degree_gate_reduced_word_image u v s0 T U hUT d
  have hT := degree_gate_reduced_offer_image u v s0 T U hUT d
  dsimp only at hE hT
  rw [hE,hT]
  have hRootC : degreeGatePaintEdge c.φ (0,1) = canonicalEdge u v :=
    degree_gate_truncated_root_physical u v s0 T d
  have hRootB : degreeGatePaintEdge b.φ (0,1) = canonicalEdge u v :=
    degree_gate_truncated_root_physical u v s0 U d
  have hWordC : degreeGateResourceCode c hc (0,1) = [] := by
    rw [degreeGateResourceCode,dite_eq_left hc.root_mem,degree_gate_resource_address_root]
  have hWordB : degreeGateResourceCode b hb (0,1) = [] := by
    rw [degreeGateResourceCode,dite_eq_left hb.root_mem,degree_gate_resource_address_root]
  rw [hRootC,hRootB,hWordC,hWordB]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

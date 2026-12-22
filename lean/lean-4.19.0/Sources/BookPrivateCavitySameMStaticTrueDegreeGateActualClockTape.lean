module

public import BookPrivateCavitySameMStaticTrueDegreeGateCalendarTape
public import BookPrivateCavitySameMStaticTrueDegreeGateActualResources
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_code_same_type_disjoint (s : DegreeGateCoverChart) (hs : DegreeGateTreeChart s)
    (t q : Offer) (ht : t∈s.roster) (hq : q∈s.roster) (hne : t≠q)
    (hType : (degreeGateCandidateCode s hs t).2=(degreeGateCandidateCode s hs q).2) :
    Disjoint
      (degreeGateOfferWordProfile (degreeGatePaintEdge s.φ (0,1))
        (degreeGateCandidateCode s hs t).1 (degreeGateCandidateCode s hs t).2)
      (degreeGateOfferWordProfile (degreeGatePaintEdge s.φ (0,1))
        (degreeGateCandidateCode s hs q).1 (degreeGateCandidateCode s hs q).2) := by
  rw [←degree_gate_code_incidence s hs t ht,←degree_gate_code_incidence s hs q hq]
  have hEq : s.physical t=s.physical q := by
    simpa only [degreeGateCandidateCode,dite_eq_left ht,dite_eq_left hq,degreeGateOfferAddress] using hType
  have hD := degree_gate_same_type_resource_disjoint s ht hq hne hEq
  apply disjoint_left.mpr
  intro w hwT hwQ
  obtain ⟨a,ha,hAw⟩ := mem_image.mp hwT
  obtain ⟨b,hb,hBw⟩ := mem_image.mp hwQ
  have hG (f : Offer) (hf : f∈s.roster) (g : Edge) (hg : g∈f.edges.toFinset) :
      g∈s.graph.toFinset :=
    List.mem_toFinset.mpr (eligible_iff_edges.mp (s.live f hf) g (List.mem_toFinset.mp hg))
  have hAB := degree_gate_resource_code_inj s hs (hG t ht a ha) (hG q hq b hb) (hAw.trans hBw.symm)
  exact disjoint_left.mp hD ha (hAB.symm ▸ hb)

theorem degree_gate_actual_chronological_calendar_tape (u v : ℕ) (s0 : Offer) (T : Finset Offer)
    (d : ℕ) (τ : Offer) (A : List Offer) (C : DegreeGateWordOffer→ℝ)
    (x : (degreeGateEdgeCatalog T).PrivateTape d (canonicalEdge u v) none) :
    let S := degreeGateCoverStart u v s0
    let G := degreeGateLayers T S d
    let hG := degree_gate_tree_layers T S (degree_gate_tree_start u v s0) d
    let F := degreeGateCandidateCode G hG
    A.toFinset=G.roster →
    A.Nodup →
    A.Pairwise (fun t q=>C (F t)≤C (F q)) →
    (∀ t∈A,C (F t)∈Set.Icc 0 1) →
    (∀ t∈A,C (F t)=0→(F t).2=τ) →
    (∀ t∈A,∀ q∈A,q≠t→0<C (F t)→C (F q)≠C (F t)) →
    (∀ i,C (degreeGateCatalogAddress T d (canonicalEdge u v) none i)=
      (degreeGateEdgeCatalog T).flattenGatedTape d (canonicalEdge u v) none x i) →
    ((0,1)∈degreeGateSetScan (fun _=>true) A G.graph.toFinset ↔
       (degreeGateEdgeCatalog T).gatedSurvives d (canonicalEdge u v) none 1 x) := by
  intro S G hG F hA hN hSort hTime hAt hTie hClock
  let e := canonicalEdge u v
  let f := degreeGateResourceCode G hG
  have hφ : degreeGatePaintEdge G.φ (0,1)=e := by
    have hEx := degree_gate_layers_extends S T (Nat.zero_le d)
    rw [hEx.edgeLabel (0,1) (degree_gate_tree_start u v s0).root_mem]
    rfl
  have hR (t : Offer) (ht : t∈A) : t∈G.roster := hA ▸ List.mem_toFinset.mpr ht
  have hLive (t : Offer) (ht : t∈A) : t.edges.toFinset⊆G.graph.toFinset :=
    fun w hw=>List.mem_toFinset.mpr (eligible_iff_edges.mp (G.live t (hR t ht)) w (List.mem_toFinset.mp hw))
  have hRoot : f (0,1)=[] := by
    change degreeGateResourceCode G hG (0,1)=[]
    rw [degreeGateResourceCode,dite_eq_left hG.root_mem,degree_gate_resource_address_root]
  have hRes : G.graph.toFinset.image f=degreeGateDirectResources T d e none :=
    degree_gate_actual_full_resources u v s0 T d
  have hRos : G.roster.image F=degreeGateDirectRoster T d e none :=
    degree_gate_cover_direct_roster u v s0 T d
  have hExact (q : DegreeGateWordOffer) :
      q∈A.map F ↔ q∈degreeGateDirectRoster T d e none := by
    rw [←hRos]
    constructor
    · intro h
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      exact mem_image_of_mem _ (hR t ht)
    · intro h
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      exact List.mem_map.mpr ⟨t,List.mem_toFinset.mp (hA.symm ▸ ht),rfl⟩
  have hOcc (q : DegreeGateWordOffer) (hq : q∈degreeGateDirectRoster T d e none) :
      ∃ t∈A,F t=q := List.mem_map.mp ((hExact q).mpr hq)
  have hCalendar : DegreeGateClockCalendar T d e none C (A.map F) 1 := by
    constructor
    · intro q hq
      obtain ⟨t,ht,rfl⟩ := hOcc q hq
      exact (hTime t ht).1
    · intro x hx y hy hne hp
      obtain ⟨a,ha,rfl⟩ := hOcc x hx
      obtain ⟨b,hb,rfl⟩ := hOcc y hy
      exact hTie a ha b hb (fun h=>hne (congrArg F h)) hp
    · intro x hx y hy hne hx0 hy0
      obtain ⟨a,ha,rfl⟩ := hOcc x hx
      obtain ⟨b,hb,rfl⟩ := hOcc y hy
      rw [←hφ]
      exact degree_gate_code_same_type_disjoint G hG a b (hR a ha) (hR b hb)
        (fun h=>hne (congrArg F h.symm)) ((hAt a ha hx0).trans (hAt b hb hy0).symm)
    · exact List.pairwise_map.mpr hSort
    · exact hN.map_on (fun a ha b hb h=>degree_gate_candidate_code_inj G hG (hR a ha) (hR b hb) h)
    · intro q
      rw [hExact]
      exact ⟨fun h=>by obtain ⟨t,ht,rfl⟩ := hOcc q h; exact ⟨h,(hTime t ht).2⟩,And.left⟩
    · norm_num
  have hTr := degree_gate_wordscan_transport f F (degreeGatePaintEdge G.φ (0,1)) A
    G.graph.toFinset G.graph.toFinset (degree_gate_resource_code_inj G hG) Subset.rfl
    (fun t ht=>⟨hLive t ht,degree_gate_code_incidence G hG t (hR t ht)⟩)
  rw [hφ,hRes] at hTr
  have hEq : ((0,1)∈degreeGateSetScan (fun _=>true) A G.graph.toFinset) ↔
      []∈degreeGateWordScan e (A.map F) (degreeGateDirectResources T d e none) := by
    rw [←hTr,←hRoot]
    constructor
    · exact fun he=>mem_image_of_mem f he
    · intro h
      obtain ⟨g,hg,hEq⟩ := mem_image.mp h
      have he := degree_gate_resource_code_inj G hG
        (degree_gate_setscan_subset _ _ _ hg) (List.mem_toFinset.mpr hG.root_mem) hEq
      exact he ▸ hg
  exact hEq.trans ((degree_gate_calendar_chronological_eq_private T d e none C
    (A.map F) 1 hCalendar).trans (degree_gate_direct_private_tape_eq T d e none C 1 x hClock))
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

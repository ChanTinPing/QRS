module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostCombinedMean
public import BookPrivateCavitySameMStaticTrueDegreeGateAncestryAtlas
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open Filter
open scoped Classical BigOperators Topology
noncomputable section

def degreeGateNativeMarkedSector (N d l r k : ℕ) (G : Graph) : Finset DegreeGateHostMarkedObject :=
  let T := liveProposals (physicalCompleteOffers N) G
  ((physicalCompleteGraph N).toFinset.filter (fun e => e∈G)).biUnion fun e =>
    let R := degreeGateDirectRoster T d e none
    ((R.product R).filter fun (m,n) => m≠n ∧ m.2=n.2 ∧ m.1.length=l ∧ n.1.length=r ∧
      (∀ i, DegreeGateSharedIndex m.1 n.1 i ↔ i<k)).image fun (m,n) =>
        (e,(m.1,n.1),m.2)

theorem degree_gate_cover_chart_birth_label_bound (N : ℕ) (T : Finset Offer)
    (C : DegreeGateCoverChart) (hT : degreeGateTyped C T) (hAll : T⊆physicalCompleteOffers N)
    (a : Offer) (ha : a∈C.roster) : C.φ a.c<N := by
  let e := degreeGatePaintEdge C.φ (a.a,a.c)
  have he : e ∈ (C.physical a).edges := by
    apply List.mem_toFinset.mp
    rw [←C.label a ha]
    exact mem_image_of_mem _ (List.mem_toFinset.mpr (by simp [Offer.edges]))
  have hLabels := mem_physicalCompleteOffers.mp (hAll (hT a ha))
  have hv : ∀ x∈(C.physical a).edges, x.1<N ∧ x.2<N := by
    intro x hx
    simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    all_goals
      constructor <;> apply mem_range.mp (hLabels ?_) <;> simp [faceVerts]
  obtain ⟨h₁,h₂⟩ := hv e he
  change max (C.φ a.a) (C.φ a.c) < N at h₂
  exact (le_max_right _ _).trans_lt h₂

theorem degree_gate_native_marked_sector_subset (N d l r k : ℕ) (G : Graph)
    (base : Offer) :
    degreeGateNativeMarkedSector N d l r k G ⊆
      degreeGateMarkedSectorImage N (physicalCompleteOffers N) G l r k := by
  intro x hx
  obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
  let A := physicalCompleteOffers N
  let T := liveProposals A G
  obtain ⟨he₀,heG⟩ := mem_filter.mp he
  have hE := physicalCompleteGraph_labels N (List.mem_toFinset.mp he₀)
  obtain ⟨⟨m,n⟩,hM,rfl⟩ := mem_image.mp hx
  obtain ⟨hR,hNe,hType,hl,hr,hCut⟩ := mem_filter.mp hM
  obtain ⟨hm,hn⟩ := Finset.mem_product.mp hR
  let C := degreeGateLayers T (degreeGateCoverStart e.1 e.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start e.1 e.2 base) d
  have heO : canonicalEdge e.1 e.2=e := by
    exact Prod.ext (min_eq_left hE.1.le) (max_eq_right hE.1.le)
  let E := degreeGateNativeAtlas e.1 e.2 base T d
  let m' := E.symm ⟨m,heO.symm ▸ hm⟩
  let n' := E.symm ⟨n,heO.symm ▸ hn⟩
  have hm' : (E m').val=m := congrArg Subtype.val (E.apply_symm_apply ⟨m,heO.symm ▸ hm⟩)
  have hn' : (E n').val=n := congrArg Subtype.val (E.apply_symm_apply ⟨n,heO.symm ▸ hn⟩)
  have hmCode : degreeGateOfferAddress C hs m'.val m'.property=m := by
    change degreeGateCandidateCode C hs m'.val=m at hm'
    simpa [degreeGateCandidateCode,m'.property] using hm'
  have hnCode : degreeGateOfferAddress C hs n'.val n'.property=n := by
    change degreeGateCandidateCode C hs n'.val=n at hn'
    simpa [degreeGateCandidateCode,n'.property] using hn'
  have hφ0 : C.φ 0=e.1 := (degree_gate_layers_extends (degreeGateCoverStart e.1 e.2 base) T (Nat.zero_le d)).φ_eq 0 (by change 0 < 2; decide)
  have hφ1 : C.φ 1=e.2 := (degree_gate_layers_extends (degreeGateCoverStart e.1 e.2 base) T (Nat.zero_le d)).φ_eq 1 (by change 1 < 2; decide)
  have hT := degree_gate_layers_typed (degreeGateCoverStart e.1 e.2 base) T (by simp [degreeGateTyped,degreeGateCoverStart]) d
  have hGeo := degree_gate_two_mark_positive_ancestry C hs m'.val n'.val m'.property n'.property
  let X := (degreeGateAncestralBirths C hs (degreeGateBirthParent m'.val) (C.live m'.val m'.property).1).toFinset ∪
    (degreeGateAncestralBirths C hs (degreeGateBirthParent n'.val) (C.live n'.val n'.property).1).toFinset
  have hBounds : ∀ b∈degreeGateEdgeVertices (degreeGatePositiveSupport X), C.φ b<N := by
    rw [degree_gate_ancestral_vertices_eq X hGeo.2.1]
    intro b hb
    simp only [mem_insert] at hb
    rcases hb with rfl|rfl|hb
    · exact hφ0.symm ▸ hE.1.trans hE.2
    · exact hφ1.symm ▸ hE.2
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      exact degree_gate_cover_chart_birth_label_bound N T C hT (filter_subset _ _) a (hGeo.1 ha)
  have hDistinct : m'.val≠n'.val := by
    intro h
    apply hNe
    exact hm'.symm.trans ((congrArg (fun x=>degreeGateCandidateCode C hs x) h).trans hn')
  have hCodeV := congrArg Prod.fst hmCode
  have hCodeW := congrArg Prod.fst hnCode
  have hmT := congrArg Prod.snd hmCode
  have hnT := congrArg Prod.snd hnCode
  have H := degree_gate_actual_marked_sector_mem N A G C hs
    (degree_gate_unique_top_layers T e.1 e.2 base d)
    (degree_gate_triangles_layers T _ (degree_gate_triangles_start _ _ _) d) hT
    (by rw [hφ0,hφ1]; exact hE.1.ne) (by simpa [degreeGatePaintEdge,hφ0,hφ1,heO] using heG)
    m'.val n'.val m'.property n'.property hDistinct (hmT.trans (hType.trans hnT.symm))
    hBounds k (by simpa only [degreeGateOfferAddress] using (fun i => (hCodeV ▸ hCodeW ▸ hCut) i))
  change (degreeGateResourceAddress C hs _ _)=m.1 at hCodeV
  change (degreeGateResourceAddress C hs _ _)=n.1 at hCodeW
  change C.physical m'.val=m.2 at hmT
  simpa [hCodeV,hCodeW,hφ0,hφ1,hmT,hl,hr] using H

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

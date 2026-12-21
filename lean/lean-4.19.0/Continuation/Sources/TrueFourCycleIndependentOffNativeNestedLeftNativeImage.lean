module

public import TrueFourCycleIndependentOffNativeNestedLeftChartPaid
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open Filter
open scoped Classical BigOperators Topology
noncomputable section

/-- Left mark is an actual positive ancestor of the right mark. -/
def offNativeNestedLeftRoster (N d l r k : ℕ) (G : Graph) : Finset DegreeGateHostMarkedObject :=
  (degreeGateNativeMarkedSector N d l r k G).filter
    (fun z=>∃ f R,z.2.1.2=z.2.1.1++(z.2.2,f)::R)

theorem off_native_nested_left_actual_paid_subset (N d l r k : ℕ) (G : Graph)
    (base : Offer) :
    offNativeNestedLeftRoster N d l r k G ⊆
      offNativeNestedLeftPaidImage N (physicalCompleteOffers N) G l r k base := by
  intro x hx
  obtain ⟨hNative,hNested⟩ := Finset.mem_filter.mp hx
  obtain ⟨e,he,hx⟩ := mem_biUnion.mp hNative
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
  obtain ⟨f,R,hNest⟩ := hNested
  change n.1=m.1++(m.2,f)::R at hNest
  have hType' : C.physical m'.val=C.physical n'.val := hmT.trans (hType.trans hnT.symm)
  have hNo : ¬Set.InjOn C.φ ↑(degreeGateEdgeVertices (degreeGatePositiveSupport X)) := by
    have hNestedAddr : degreeGateOfferAddress C hs n'.val n'.property=(m.1++(m.2,f)::R,m.2) :=
      hnCode.trans (Prod.ext hNest hType.symm)
    have hAdmission : (m.1++(m.2,f)::R,m.2)∈degreeGateDirectRoster T d e none := by
      rw [←hNest,hType]
      exact hn
    exact off_short_native_nested_actual_not_injective C hs T d e m'.val n'.val m'.property n'.property
      m.2 m.1 f R hmCode hNestedAddr hAdmission
  have hAt : n.1[m.1.length]?=some (m.2,f) := by
    rw [hNest,List.getElem?_append_right (by omega)]
    simp
  change (degreeGateResourceAddress C hs _ _)=m.1 at hCodeV
  change (degreeGateResourceAddress C hs _ _)=n.1 at hCodeW
  change C.physical m'.val=m.2 at hmT
  have hAt' : ∃ g,
      (degreeGateResourceAddress C hs (degreeGateBirthParent n'.val) (C.live n'.val n'.property).1)[(degreeGateResourceAddress C hs (degreeGateBirthParent m'.val) (C.live m'.val m'.property).1).length]? =
      some (C.physical m'.val,g) := by
    rw [hCodeV,hCodeW,hmT]
    exact ⟨f,hAt⟩
  have H := off_native_nested_left_actual_chart_paid_mem N A G base C hs
    (degree_gate_unique_top_layers T e.1 e.2 base d)
    (degree_gate_triangles_layers T _ (degree_gate_triangles_start _ _ _) d) hT
    (by rw [hφ0,hφ1]; exact hE.1.ne) (by simpa [degreeGatePaintEdge,hφ0,hφ1,heO] using heG)
    m'.val n'.val m'.property n'.property hDistinct hType'
    hBounds k (by simpa only [degreeGateOfferAddress] using (fun i => (hCodeV ▸ hCodeW ▸ hCut) i))
    hNo hAt'
  simpa [hCodeV,hCodeW,hφ0,hφ1,hmT,hl,hr] using H

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

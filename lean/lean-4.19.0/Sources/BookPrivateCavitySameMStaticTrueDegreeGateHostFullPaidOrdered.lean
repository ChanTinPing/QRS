module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostArbitraryEnds
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPlanSupport
public import BookPrivateCavitySameMStaticTrueDegreeGateHostChartEmbedding
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

set_option maxHeartbeats 600000 in
theorem degree_gate_chart_paid_prefix_roster_ordered (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (hUnique : degreeGateUniqueBirthTop C) (T : Finset Offer) (hT : degreeGateTyped C T)
    (G : Graph) (hG : ∀ t∈T,Eligible G t)
    (e f : Edge) (he : e∈C.graph) (hf : f∈C.graph) (N : ℕ)
    (hRoot : degreeGatePaintEdge C.φ (0,1)∈G)
    (k : ℕ) (hK : k≤(degreeGateResourceAddress C hs e he).length)
    (hK' : k≤(degreeGateResourceAddress C hs f hf).length)
    (hCut : ∀ i,DegreeGateSharedIndex (degreeGateResourceAddress C hs e he)
      (degreeGateResourceAddress C hs f hf) i ↔ i<k) :
    let V := degreeGateResourceAddress C hs e he
    let W := degreeGateResourceAddress C hs f hf
    let l := V.length-k
    let r := W.length-k
    let P := degreeGateForkPlan k l r (degreeGatePhysicalForkCode (C.φ 0,C.φ 1) V W k hK)
    let X := (degreeGateAncestralBirths C hs e he).toFinset∪(degreeGateAncestralBirths C hs f hf).toFinset
    let U := degreeGateEdgeVertices (degreeGatePositiveSupport X)
    (∀ x∈U,C.φ x<N) → Set.InjOn C.φ ↑U →
    ∀ (a b : ℕ), a∈U → b∈U → a≠b → canonicalEdge (C.φ a) (C.φ b)∈G →
      canonicalEdge (C.φ a) (C.φ b)∉(degreeGatePositiveSupport X).image (degreeGatePaintEdge C.φ) →
    ∃ (x : Edge) (s : ℕ) (I : DegreeGatePlanLabels N s),
      s=k+l+r ∧ x.1<x.2 ∧ x.2<s+2 ∧ x∉degreeGateSlotTemplate (degreeGateSymbolicParents P s) ∧
      I∈degreeGatePaidPrefixRoster P x G ∧
      (Finset.univ.image fun j=>(I j).val)=U.image C.φ ∧
      degreeGatePaintEdge (degreeAuxFill I) x=canonicalEdge (C.φ a) (C.φ b) ∧
      (List.range' 2 s).map (degreeAuxFill I) =
        (degreeGatePhysicalForkMergedTrace (C.φ 0,C.φ 1) V W k).map Prod.snd ∧
      degreeGatePairMap (degreeAuxFill I) (0,1)=(C.φ 0,C.φ 1) := by
  intro V W l r P X U hU hInj a b ha hb hNe hEdge hOutside
  let root := (C.φ 0,C.φ 1)
  let A := degreeGateAncestralBirths C hs e he
  let B := degreeGateAncestralBirths C hs f hf
  let L := A++B.drop k
  let s := L.length
  have hL : L.toFinset=X := degree_gate_chart_merged_toFinset C hs e f he hf k (fun i hi=>(hCut i).mpr hi)
  have hN : L.Nodup := degree_gate_chart_merged_ancestry_nodup C hs e f he hf k (fun i hi=>(hCut i).mp hi)
  obtain ⟨hA,hAAn,_⟩ := degree_gate_ancestral_births_geom C hs e he
  obtain ⟨hB,hBAn,_⟩ := degree_gate_ancestral_births_geom C hs f hf
  have hR : L.toFinset⊆C.roster := hL.symm ▸ union_subset hA hB
  have hAnc : DegreeGateAncestral L.toFinset := by
    rw [hL]
    intro t ht
    change t∈A.toFinset∪B.toFinset at ht
    change (t.a,t.b)∈degreeGatePositiveSupport (A.toFinset∪B.toFinset)
    rw [degree_gate_union_positive_support]
    exact (mem_union.mp ht).elim (fun h=>mem_union_left _ (hAAn _ h)) (fun h=>mem_union_right _ (hBAn _ h))
  obtain ⟨I,hI,hOf,hImage⟩ := degree_gate_chart_fresh_embedding C hUnique L hN hR hAnc N
    (by rw [hL]; exact hU) (by rw [hL]; exact hInj)
  rw [hL] at hImage
  have hMa : C.φ a∈(univ : Finset (Fin (s+2))).image (fun i=>(I i).val) := by rw [hImage]; exact mem_image_of_mem _ ha
  have hMb : C.φ b∈(univ : Finset (Fin (s+2))).image (fun i=>(I i).val) := by rw [hImage]; exact mem_image_of_mem _ hb
  obtain ⟨i,_,hi⟩ := mem_image.mp hMa
  obtain ⟨j,_,hj⟩ := mem_image.mp hMb
  have hij : i.val≠j.val := by
    intro h
    have hin : i=j := Fin.ext h
    rw [hin, hj] at hi
    exact hNe (hInj hb ha hi).symm
  let x := canonicalEdge i.val j.val
  have hx : x.1<x.2 := by
    unfold x canonicalEdge
    omega
  have hxN : x.2<s+2 := by
    have hi := i.isLt
    have hj := j.isLt
    dsimp [x,canonicalEdge]
    omega
  have hPaint : degreeGatePaintEdge (degreeAuxFill I) x=canonicalEdge (C.φ a) (C.φ b) := by
    rw [show x=canonicalEdge i.val j.val by rfl,degree_gate_paint_comm_canonical]
    simp [degreeAuxFill,i.isLt,j.isLt,hi,hj]
  have hLen : s=k+l+r := by
    have hVe := degree_gate_chart_word_length C hs T hT e he
    have hWe := degree_gate_chart_word_length C hs T hT f hf
    change V.length=A.length at hVe
    change W.length=B.length at hWe
    dsimp [s,L,l,r]
    have hkV : k≤V.length := hK
    rw [List.length_append,List.length_drop,←hVe,←hWe,Nat.add_sub_of_le hkV]
  let labels := (degreeGatePhysicalForkMergedLabels root V W k).map Prod.fst
  have hLabels : labels=L.map (fun t=>C.φ t.c) := by
    have hV := degree_gate_address_oriented_birth_labels C hs T hT e he
    have hW := degree_gate_address_oriented_birth_labels C hs T hT f hf
    change (degreeGateOrientedWords root V).map Prod.fst=A.map _ at hV
    change (degreeGateOrientedWords root W).map Prod.fst=B.map _ at hW
    simp [labels,degreeGatePhysicalForkMergedLabels,List.map_drop,hV,hW,L]
  change List.ofFn (fun i=>(I i).val)=(0::1::L.map Offer.c).map C.φ at hOf
  simp only [List.map_cons,List.map_map,Function.comp_def] at hOf
  rw [←hLabels] at hOf
  obtain ⟨h0,h1,hTail⟩ := degree_gate_plan_label_snoc_tail I (C.φ 0) (C.φ 1) labels hOf
  have hReplay : degreeGateHostPlanReplay (degreeGatePairMap (degreeAuxFill I) (0,1))
      P ((List.range' 2 s).map (degreeAuxFill I)) = degreeGatePhysicalForkMergedTrace root V W k := by
    rw [show degreeGatePairMap (degreeAuxFill I) (0,1)=root from Prod.ext h0 h1,hTail]
    exact degree_gate_physical_fork_replay_exact root V W k hK hK' (fun i hi=>(hCut i).mpr hi)
  have hEdges : degreeGateRealTraceEdges (degreeGatePhysicalForkMergedTrace root V W k) =
      degreeGateRealTraceEdges (degreeGateRealWordTrace root V)∪
      degreeGateRealTraceEdges (degreeGateRealWordTrace root W) :=
    degree_gate_fork_trace_exact_support root V W k (fun i hi=>(hCut i).mpr hi)
  have hSup : degreeAuxPhysicalMotif (degreeGateSlotTemplate (degreeGateSymbolicParents P s)) I =
      (degreeGatePositiveSupport X).image (degreeGatePaintEdge C.φ) := by
    rw [degree_gate_paid_plan_support_eq,hReplay,hEdges]
    change insert (degreeGatePaintEdge (degreeAuxFill I) (0,1)) _ = _
    rw [show degreeGatePaintEdge (degreeAuxFill I) (0,1)=degreeGatePaintEdge C.φ (0,1) by
      simp [degreeGatePaintEdge,h0,h1]]
    rw [degree_gate_chart_address_edges C hs T hT e he,degree_gate_chart_address_edges C hs T hT f hf]
    simp [X,degree_gate_union_positive_support,degree_gate_positive_support_shape,
      Finset.image_union,Finset.image_insert,Finset.insert_union]
    have hBi : (A.toFinset∪B.toFinset).biUnion degreeGateSpokes =
        (A.toFinset.biUnion degreeGateSpokes)∪(B.toFinset.biUnion degreeGateSpokes) := by
      ext z
      simp [mem_biUnion,or_and_right]
      exact exists_or
    rw [hBi,Finset.image_union]
  have hAbsent : x∉degreeGateSlotTemplate (degreeGateSymbolicParents P s) := by
    intro H
    have hM : degreeGatePaintEdge (degreeAuxFill I) x∈
        degreeAuxPhysicalMotif (degreeGateSlotTemplate (degreeGateSymbolicParents P s)) I :=
      mem_image_of_mem _ H
    rw [hSup,hPaint] at hM
    exact hOutside hM
  have hLabelsTrace : labels=(degreeGatePhysicalForkMergedTrace root V W k).map Prod.snd :=
    (degree_gate_fork_trace_map_labels root V W k).symm
  refine ⟨x,s,I,hLen,hx,hxN,hAbsent,?_,hImage,hPaint,hTail.trans hLabelsTrace,Prod.ext h0 h1⟩
  apply mem_filter.mpr
  refine ⟨mem_univ _,hI,?_,?_,?_⟩
  · simpa [degreeGatePaintEdge,h0,h1] using hRoot
  · change degreeGatePaintEdge (degreeAuxFill I) x∈G
    rw [hPaint]
    exact hEdge
  · rw [hReplay]
    have hVL := degree_gate_address_allowed C hs T hT e he
    have hWL := degree_gate_address_allowed C hs T hT f hf
    intro z hz
    rcases List.mem_append.mp hz with H|H
    · exact degree_gate_oriented_trace_spokes_live G T hG root none V hVL z H
    · exact degree_gate_oriented_trace_spokes_live G T hG root none W hWL z (List.mem_of_mem_drop H)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

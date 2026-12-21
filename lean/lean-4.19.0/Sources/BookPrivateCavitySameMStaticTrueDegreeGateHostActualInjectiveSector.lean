module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostInjectiveInventory
public import BookPrivateCavitySameMStaticTrueDegreeGateHostRepeatPattern
public import BookPrivateCavitySameMStaticTrueDegreeGateHostInjectivePaid
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_reindex_trace_range (F : List ((ℕ×ℕ)×ℕ)) :
    degreeGateReindexTrace F (List.range F.length) = F := by
  unfold degreeGateReindexTrace
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp [List.getElem?_eq_getElem hi]

def DegreeGateCountedInjective (N : ℕ) (A : Finset Offer) (G : Graph) (root : ℕ×ℕ)
    (l r k : ℕ) (D : DegreeGateForkPlanCode k (l-k) (r-k)) (O : List ℕ) (t : Offer) : Prop :=
  let s := k+(l-k)+(r-k)
  let P := degreeGateForkPlan k (l-k) (r-k) D
  let E := fun I : DegreeGatePlanLabels N s =>
    degreeGateCountDecodedEnds A l r k (degreeGateForkBit D) D.2 (List.range (l+(r-k))) I
      (degreeGateCountPrefix I)
  ∃ x : Edge, ∃ I : DegreeGatePlanLabels N s,
    x.1<x.2 ∧ x.2<s+2 ∧ x∉degreeGateSlotTemplate (degreeGateSymbolicParents P s) ∧
    degreeGateCountRoot I=root ∧ degreeGateCountPrefix I=O ∧
    (I,t) ∈ degreeGateHostInjectiveInventory N s A P x E G

theorem degree_gate_actual_injective_sector (N : ℕ) (A : Finset Offer) (G : Graph)
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C) (hUnique : degreeGateUniqueBirthTop C)
    (hTri : degreeGateTrianglesAreBirths C) (hT : degreeGateTyped C (liveProposals A G))
    (hRG : degreeGatePaintEdge C.φ (0,1)∈G)
    (m n : Offer) (hm : m∈C.roster) (hn : n∈C.roster)
    (hDistinct : m≠n) (hType : C.physical m=C.physical n) :
    let e := degreeGateBirthParent m
    let f := degreeGateBirthParent n
    let he := (C.live m hm).1
    let hf := (C.live n hn).1
    let V := degreeGateResourceAddress C hs e he
    let W := degreeGateResourceAddress C hs f hf
    let X := degreeGateAncestralBirths C hs e he
    let Y := degreeGateAncestralBirths C hs f hf
    let U := degreeGateEdgeVertices (degreeGatePositiveSupport (X.toFinset∪Y.toFinset))
    let root := (C.φ 0,C.φ 1)
    (∀ x∈U,C.φ x<N) → Set.InjOn C.φ ↑U →
    ∃ (k : ℕ) (hk : k≤V.length) (_hk' : k≤W.length),
      (∀ i,DegreeGateSharedIndex V W i ↔ i < k) ∧
      let F := degreeGatePhysicalForkMergedTrace root V W k
      let D := degreeGatePhysicalForkCode root V W k hk
      DegreeGateCountedInjective N A G root V.length W.length k D (F.map Prod.snd) (C.physical m) := by
  intro e f he hf V W X Y U root hU hInj
  let T := liveProposals A G
  have hEligible (t : Offer) (ht : t∈T) : Eligible G t := (mem_filter.mp ht).2
  have hV := degree_gate_address_allowed C hs T hT e he
  have hW := degree_gate_address_allowed C hs T hT f hf
  obtain ⟨k,hK,hK',hCut⟩ := degree_gate_shared_has_cut V W
  have hx := degree_gate_injective_pair_paid_vertices C hs hTri m n hm hn hDistinct hType hInj
  obtain ⟨hNe,a,ha,b,hb,hab,hM,hOutside⟩ := hx
  have hLive := eligible_iff_edges.mp (hEligible (C.physical m) (hT m hm)) _ hM
  let F := degreeGatePhysicalForkMergedTrace root V W k
  let D := degreeGatePhysicalForkCode root V W k hK
  let P := degreeGateForkPlan k (V.length-k) (W.length-k) D
  have hPaid := degree_gate_chart_paid_prefix_roster_ordered C hs hUnique T hT G hEligible e f he hf
    N hRG k hK hK' hCut hU hInj a b ha hb hab hLive hOutside
  obtain ⟨x,s,I,hS,hx',hxN,hSymbol,hMem,_,_,hPr,hRt⟩ := hPaid
  have hS' : s=k+(V.length-k)+(W.length-k) := hS
  subst s
  have hF : F.length=V.length+(W.length-k) := by
    simp [F,degreeGatePhysicalForkMergedTrace,degreeGateRealWordTrace,degree_gate_oriented_trace_length]
  let Z := List.range (V.length+(W.length-k))
  have hZF : degreeGateReindexTrace F Z=F := by
    unfold Z
    rw [←hF,degree_gate_reindex_trace_range]
  have hSub : T⊆A := filter_subset _ _
  have hMatch := degree_gate_actual_fork_matches A root V W k hK
    (degree_gate_allowed_word_monotone T A hSub _ _ _ hV)
    (degree_gate_allowed_word_monotone T A hSub _ _ _ hW) (fun i hi=>(hCut i).mpr hi) Z
  have hMatch' : degreeGateForkMatches A root V.length W.length k (degreeGateForkBit D) D.2 Z
      (F.map Prod.snd) (V,W) := by
    change degreeGateForkMatches A root V.length W.length k (degreeGateForkBit D) D.2 Z
      ((degreeGateReindexTrace F Z).map Prod.snd) (V,W) at hMatch
    rwa [hZF] at hMatch
  have hPr' : degreeGateCountPrefix I=F.map Prod.snd := hPr
  have hRt' : degreeGateCountRoot I=root := hRt
  have hMatch'' : degreeGateForkMatches A (degreeGateCountRoot I) V.length W.length k
      (degreeGateForkBit D) D.2 Z (degreeGateCountPrefix I) (V,W) := by
    rwa [hPr',hRt']
  have hEnds := degree_gate_count_generic_decoded_ends_exact A V.length W.length k hK
    (degreeGateForkBit D) D.2 Z (fun i hi=>List.mem_range.mpr hi) (degreeGateCountPrefix I) I V W hMatch''
  have hmE := degree_gate_address_current C hs e he
  have hnE := degree_gate_address_current C hs f hf
  change degreeGateWordEnd (degreeGateOrderedState root) V=degreeGatePaintEdge C.φ e at hmE
  change degreeGateWordEnd (degreeGateOrderedState root) W=degreeGatePaintEdge C.φ f at hnE
  have hEE : degreeGateCountDecodedEnds A V.length W.length k (degreeGateForkBit D) D.2 Z I
      (degreeGateCountPrefix I)=(degreeGatePaintEdge C.φ e,degreeGatePaintEdge C.φ f) := by
    rw [hEnds,hRt',hmE,hnE]
  let J := fun I : DegreeGatePlanLabels N (k+(V.length-k)+(W.length-k)) =>
    degreeGateCountDecodedEnds A V.length W.length k (degreeGateForkBit D) D.2 Z I (degreeGateCountPrefix I)
  have hIn : (I,C.physical m)∈degreeGateHostInjectiveInventory N _ A P x J G := by
    apply mem_biUnion.mpr
    refine ⟨I,hMem,?_⟩
    change (I,C.physical m) ∈ (if (J I).1=(J I).2 then ∅ else _)
    have hJ : J I = _ := hEE
    rw [hJ,if_neg hNe]
    apply mem_image.mpr
    refine ⟨C.physical m, mem_filter.mpr ⟨hT m hm,?_,?_⟩,rfl⟩
    · rw [←List.mem_toFinset,←C.label m hm]
      exact mem_image_of_mem _ (List.mem_toFinset.mpr (by simp [e,degreeGateBirthParent,Offer.edges]))
    · rw [hType,←List.mem_toFinset,←C.label n hn]
      exact mem_image_of_mem _ (List.mem_toFinset.mpr (by simp [f,degreeGateBirthParent,Offer.edges]))
  have H : DegreeGateCountedInjective N A G root V.length W.length k D (F.map Prod.snd) (C.physical m) :=
    ⟨x,I,hx',hxN,hSymbol,hRt',hPr',hIn⟩
  exact ⟨k,hK,hK',hCut,H⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import TrueFourCycleIndependentOffNativeMultipleRepeatPaidTerminal
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- Extract all requested repeated-slot charges from the literal chart,
with the original old chord, ordered paths, and one live physical mark. -/
theorem off_native_actual_chart_paid_multiplicity (N : ℕ) (A : Finset Offer) (G : Graph)
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C) (hUnique : degreeGateUniqueBirthTop C)
    (hTri : degreeGateTrianglesAreBirths C) (hT : degreeGateTyped C (liveProposals A G))
    (hRoot : C.φ 0≠C.φ 1) (hRG : degreeGatePaintEdge C.φ (0,1)∈G)
    (Dmax r : ℕ) (m n : Offer) (hm : m∈C.roster) (hn : n∈C.roster)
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
    (∀ x∈U,C.φ x<N) → ¬Set.InjOn C.φ ↑U →
    (r≤U.card-(U.image C.φ).card) → V.length+W.length≤Dmax →
    ∃ (k : ℕ) (hk : k≤V.length) (_hk' : k≤W.length),
      (∀ i,DegreeGateSharedIndex V W i ↔ i < k) ∧
      ∃ j₁≤V.length, ∃ j₂≤W.length, ∃ q < V.length+(W.length-k),
        let R := degreeGateEarlierForkSlots V.length j₁ j₂ k
        let Z := degreeGateRepeatSchedule (V.length+(W.length-k)) q R
        let F := degreeGatePhysicalForkMergedTrace root V W k
        let D := degreeGatePhysicalForkCode root V W k hk
        q∉R ∧ R⊆range (V.length+(W.length-k)) ∧
        ∃ x : Edge, ∃ I : DegreeGatePlanLabels N R.card, ∃ Q : List DegreeGateCompletionSlot,
          let P := degreeGateReindexPlan (degreeGateForkPlan k (V.length-k) (W.length-k) D) Z
          let O := (degreeGateReindexTrace F Z).map Prod.snd
          let ends := degreeGateCountDecodedEnds (N:=N) (s:=R.card) A V.length W.length k (degreeGateForkBit D) D.2 Z
          x.1<x.2 ∧ x.2<R.card+2 ∧ x∉degreeGateSlotTemplate (degreeGateSymbolicParents P R.card) ∧
          degreeGateCountRoot I=root ∧ Q.count .repeated=r ∧
          Q.count .fresh+r=V.length+(W.length-k)-R.card ∧
          (I,O,C.physical m)∈offNativeActualMultiRepeatPaidInventory N R.card Dmax A Q P x
            (degreeGateCountReplayParent P) degreeGateCountPrefix
            (fun g L => let E := ends g L
                        (liveProposals A G).filter fun t =>
                          canonicalEdge E.1.1 E.1.2∈t.edges ∧ canonicalEdge E.2.1 E.2.2∈t.edges) G := by
  intro e f he hf V W X Y U root hU hNon hDef hDepth
  let T := liveProposals A G
  have hEligible (t : Offer) (ht : t∈T) : Eligible G t := (mem_filter.mp ht).2
  have hV := degree_gate_address_allowed C hs T hT e he
  have hW := degree_gate_address_allowed C hs T hT f hf
  obtain ⟨k,hK,hK',hCut⟩ := degree_gate_shared_has_cut V W
  let L := X++Y.drop k
  have hL : L.toFinset=X.toFinset∪Y.toFinset :=
    degree_gate_chart_merged_toFinset C hs e f he hf k (fun i hi=>(hCut i).mpr hi)
  have hLenV : V.length=X.length := degree_gate_chart_word_length C hs T hT e he
  have hLenW : W.length=Y.length := degree_gate_chart_word_length C hs T hT f hf
  have hLL : L.length=V.length+(W.length-k) := by simp [L,hLenV,hLenW]
  have hFirst := degree_gate_first_repeat_exact_paid_prefix C hs hUnique hTri hRoot m n hm hn hDistinct hType hNon
  obtain ⟨t,ht,i,hi,j,hj,hPrior,hInj,hOld,z,hz,hz₁,hz₂,hEdge,hExtra⟩ := hFirst
  have htL : t∈L := List.mem_toFinset.mp (hL.symm ▸ ht)
  let S := degreeGatePriorBirths L.toFinset t.c
  let U' := degreeGateEdgeVertices (degreeGatePositiveSupport S)
  have hSet : S=(X.take i).toFinset∪(Y.take j).toFinset := by
    change degreeGatePriorBirths L.toFinset t.c=_
    rw [hL]
    exact hPrior
  have hUn : ∀ x∈U',C.φ x<N := by
    intro x hx
    apply hU x
    obtain ⟨w,hw,hx'⟩ := mem_biUnion.mp hx
    have hS : S⊆X.toFinset∪Y.toFinset := hL ▸ filter_subset _ _
    exact mem_biUnion.mpr ⟨w,degree_gate_support_mono _ _ hS hw,hx'⟩
  have hActive : C.physical t∈T := hT _ ((degree_gate_two_mark_positive_ancestry C hs m n hm hn).1 ht)
  have hLive : canonicalEdge (C.φ z.1) (C.φ z.2)∈G := eligible_iff_edges.mp (hEligible _ hActive) _ hEdge
  have hPaid := degree_gate_actual_paid_pivot C hs hUnique T hT G hEligible N hRG e f he hf k hK hK' hCut t htL hUn
    (by change Set.InjOn C.φ ↑(degreeGateEdgeVertices (degreeGatePositiveSupport S)); rwa [hSet])
    (by change C.φ t.c ∈ (degreeGateEdgeVertices (degreeGatePositiveSupport S)).image C.φ; rwa [hSet])
    z.1 z.2
    (by change z.1 ∈ degreeGateEdgeVertices (degreeGatePositiveSupport S); rwa [hSet])
    (by change z.2 ∈ degreeGateEdgeVertices (degreeGatePositiveSupport S); rwa [hSet])
    hz.ne hLive (by
      change degreeGatePaintEdge C.φ z ∉ (degreeGatePositiveSupport S).image (degreeGatePaintEdge C.φ)
      rwa [hSet])

  let q := L.idxOf t
  have hqL : q<L.length := List.idxOf_lt_length_iff.mpr htL
  have hq : q<V.length+(W.length-k) := hLL ▸ hqL
  obtain ⟨j₁,h₁,j₂,h₂,hSlots⟩ := degree_gate_chart_cut_pattern X Y k (hLenV ▸ hK) (hLenW ▸ hK')
    (degree_gate_ancestral_top_order C hs e he).2 (degree_gate_ancestral_top_order C hs f hf).2 t
  let R := degreeGateEarlierForkSlots V.length j₁ j₂ k
  have hAge : degreeGateBirthAgeIndices L t.c=R := by simpa only [R,hLenV] using hSlots
  have hqR : q∉R := by
    rw [←hAge,degree_gate_birth_age_indexed L t.c q t (List.getElem?_idxOf htL)]
    exact Nat.lt_irrefl _
  have hR : R⊆range (V.length+(W.length-k)) := by rw [←hAge,←hLL]; exact filter_subset _ _
  let Z := degreeGateRepeatSchedule (V.length+(W.length-k)) q R
  let F := degreeGatePhysicalForkMergedTrace root V W k
  let J := degreeGateReindexTrace F Z
  let D := degreeGatePhysicalForkCode root V W k hK
  let P := degreeGateForkPlan k (V.length-k) (W.length-k) D
  have hPaid' : DegreeGateActualPaidResult N R.card (degreeGateReindexPlan P Z) G
      (U'.image C.φ) J root (C.φ t.c) := by
    unfold J Z
    rw [←hAge,←hLL]
    exact hPaid
  have hReplay : degreeGateHostPlanReplay root (degreeGateReindexPlan P Z) (J.map Prod.snd)=J := by
    unfold J Z
    rw [←hAge,←hLL]
    exact degree_gate_actual_repeat_order_replays C hs T hT e f he hf k hK hK' hCut t htL
  have hSub : T⊆A := filter_subset _ _
  have hMatch := degree_gate_actual_fork_matches A root V W k hK
    (degree_gate_allowed_word_monotone T A hSub _ _ _ hV)
    (degree_gate_allowed_word_monotone T A hSub _ _ _ hW) (fun i hi=>(hCut i).mpr hi) Z
  have hmE := degree_gate_address_current C hs e he
  have hnE := degree_gate_address_current C hs f hf
  change degreeGateWordEnd (degreeGateOrderedState root) V=degreeGatePaintEdge C.φ e at hmE
  change degreeGateWordEnd (degreeGateOrderedState root) W=degreeGatePaintEdge C.φ f at hnE
  have hmT : degreeGateWordEnd (degreeGateOrderedState root) V∈(C.physical m).edges := by
    rw [hmE,←List.mem_toFinset,←C.label m hm]
    exact mem_image_of_mem _ (List.mem_toFinset.mpr (by simp [e,degreeGateBirthParent,Offer.edges]))
  have hnT : degreeGateWordEnd (degreeGateOrderedState root) W∈(C.physical m).edges := by
    rw [hType,hnE,←List.mem_toFinset,←C.label n hn]
    exact mem_image_of_mem _ (List.mem_toFinset.mpr (by simp [f,degreeGateBirthParent,Offer.edges]))
  have hAnc : DegreeGateAncestral (X.toFinset∪Y.toFinset) := by
    intro t ht
    rw [degree_gate_union_positive_support]
    exact (mem_union.mp ht).elim
      (fun ht=>mem_union_left _ ((degree_gate_ancestral_births_geom C hs e he).2.1 _ ht))
      (fun ht=>mem_union_right _ ((degree_gate_ancestral_births_geom C hs f hf).2.1 _ ht))
  have hPainting : insert root.1 (insert root.2 (J.map Prod.snd).toFinset)=U.image C.φ :=
    off_native_reindexed_chart_support_paint C hs T hT e f he hf k
      (fun i hi=>(hCut i).mpr hi) q R hq hR hAnc
  have hCard : U.card=V.length+(W.length-k)+2 :=
    off_native_chart_fork_support_card C hs hUnique T hT e f he hf k hCut
  have hLength : J.length=V.length+(W.length-k) := by
    unfold J
    rw [degreeGateReindexTrace,List.length_map]
    have hSet : Z.toFinset=range (V.length+(W.length-k)) := by
      ext i
      rw [List.mem_toFinset,mem_range]
      exact degree_gate_repeat_schedule_mem _ _ _ hq hR i
    rw [←Finset.card_range (n:=(V.length+(W.length-k))),←hSet]
    exact (List.toFinset_card_of_nodup (degree_gate_repeat_schedule_nodup _ _ _ hqR)).symm
  have hFlen : F.length=V.length+(W.length-k) := by
    simp [F,degreeGatePhysicalForkMergedTrace,degree_gate_oriented_trace_length]
  have hBirth := degree_gate_merged_reindex_live_birth_options T root none V W k hV hW Z
    (fun i hi => hFlen.symm ▸ (degree_gate_repeat_schedule_mem _ _ _ hq hR i).mp hi)
  let ends := degreeGateCountDecodedEnds (N:=N) (s:=R.card) A V.length W.length k (degreeGateForkBit D) D.2 Z
  have hEnds (I : DegreeGatePlanLabels N R.card) (hI : degreeGateCountRoot I=root) :
      let E := ends I (J.map Prod.snd)
      canonicalEdge E.1.1 E.1.2∈(C.physical m).edges ∧
        canonicalEdge E.2.1 E.2.2∈(C.physical m).edges := by
    have hM : degreeGateForkMatches A (degreeGateCountRoot I) V.length W.length k
        (degreeGateForkBit D) D.2 Z (J.map Prod.snd) (V,W) := hI.symm ▸ hMatch
    have hE := degree_gate_count_decoded_ends_exact A V.length W.length k hK
      (degreeGateForkBit D) D.2 q R hq hR (J.map Prod.snd) I V W hM
    change ends I (J.map Prod.snd)=_ at hE
    dsimp only
    rw [hE,hI]
    exact ⟨by rwa [degree_gate_terminal_word_end_canonical _ _ _ _ hV],
      by rwa [degree_gate_terminal_word_end_canonical _ _ _ _ hW]⟩
  have hLenD : J.length≤Dmax := by omega
  have hSize : U.card=J.length+2 := hLength.symm ▸ hCard
  obtain ⟨x,I,Q,hx,hxN,hAbsent,hRoot',hRep,hFresh,hInv⟩ :=
    off_native_actual_paid_chart_mark_multi N R.card A G (degreeGateReindexPlan P Z) root J
      (U'.image C.φ) (C.φ t.c) (C.physical m) ends U C.φ Dmax r hSize hLenD hPainting hDef
      hPaid' hReplay hBirth (hT _ hm) hEnds
  exact ⟨k,hK,hK',hCut,j₁,hLenV.symm ▸ h₁,j₂,hLenW.symm ▸ h₂,q,hq,hqR,hR,
    x,I,Q,hx,hxN,hAbsent,hRoot',hRep,hLength ▸ hFresh,hInv⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

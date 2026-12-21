module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostLabelsEmbedding
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPlanSupport
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPlanPrefix
public import BookPrivateCavitySameMStaticTrueDegreeGateExtraEdge
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_replayed_paid_prefix (N s u v : ℕ) (G : Graph)
    (P : ℕ→Option (ℕ×Bool)) (W : List ((ℕ×ℕ)×ℕ))
    (hReplay : degreeGateHostPlanReplay (u,v) P (W.map Prod.snd)=W)
    (hS : s≤W.length) (hRoot : canonicalEdge u v∈G) :
    let B := (W.take s).map Prod.snd
    let L := u::v::B
    L.Nodup → (∀ x∈L,x<N) →
    (∀ z ∈ W.take s, canonicalEdge z.1.1 z.2∈G ∧ canonicalEdge z.1.2 z.2∈G) →
    ∀ (a b : ℕ), a∈L → b∈L → a≠b →
      canonicalEdge a b∈G →
      canonicalEdge a b∉insert (canonicalEdge u v) (degreeGateRealTraceEdges (W.take s)) →
    ∃ x : Edge,∃ I : DegreeGatePlanLabels N s,
      x.1<x.2 ∧ x.2<s+2 ∧ x∉degreeGateSlotTemplate (degreeGateSymbolicParents P s) ∧
      I∈degreeGatePaidPrefixRoster P x G ∧
      Finset.univ.image (fun i=>(I i).val)=L.toFinset ∧
      degreeGatePaintEdge (degreeAuxFill I) x=canonicalEdge a b ∧
      ((List.range' 2 s).map (degreeAuxFill I)) = B ∧
      degreeGatePairMap (degreeAuxFill I) (0,1) = (u,v) := by
  intro B L hN hV hSp a b ha hb hab hC hExtra
  have hS' : B.length=s := by simp [B,Nat.min_eq_left hS]
  obtain ⟨I,hI,hOF,hIm⟩ := degree_gate_fin_embedding_from_labels N s u v B hS' hN hV
  obtain ⟨h0,h1,hTail⟩ := degree_gate_plan_label_snoc_tail I u v B hOF
  have hPaidRep : degreeGateHostPlanReplay (degreeGatePairMap (degreeAuxFill I) (0,1)) P
      ((List.range' 2 s).map (degreeAuxFill I))=W.take s := by
    rw [show degreeGatePairMap (degreeAuxFill I) (0,1)=(u,v) from Prod.ext h0 h1,hTail]
    have H := degree_gate_host_plan_replay_take (u,v) P (W.map Prod.snd) s
    rw [hReplay,←List.map_take] at H
    exact H.symm
  have ha' : a∈(univ : Finset (Fin (s+2))).image (fun i=>(I i).val) := by
    rw [hIm]
    exact List.mem_toFinset.mpr ha
  have hb' : b∈(univ : Finset (Fin (s+2))).image (fun i=>(I i).val) := by
    rw [hIm]
    exact List.mem_toFinset.mpr hb
  obtain ⟨i,_,hi⟩ := mem_image.mp ha'
  obtain ⟨j,_,hj⟩ := mem_image.mp hb'
  have hIJ : i.val≠j.val := by
    intro h
    have H : i=j := Fin.ext h
    rw [H,hj] at hi
    exact hab hi.symm
  let x := canonicalEdge i.val j.val
  have hOrd : x.1<x.2 := by dsimp [x,canonicalEdge]; omega
  have hxN : x.2<s+2 := by
    have hi := i.isLt
    have hj := j.isLt
    dsimp [x,canonicalEdge]
    omega
  have hPaint : degreeGatePaintEdge (degreeAuxFill I) x=canonicalEdge a b := by
    rw [show x=canonicalEdge i.val j.val by rfl,degree_gate_paint_comm_canonical]
    simp [degreeAuxFill,i.isLt,j.isLt,hi,hj]
  have hAbsent : x∉degreeGateSlotTemplate (degreeGateSymbolicParents P s) := by
    intro h
    have H : degreeGatePaintEdge (degreeAuxFill I) x∈
        degreeAuxPhysicalMotif (degreeGateSlotTemplate (degreeGateSymbolicParents P s)) I :=
      mem_image_of_mem _ h
    rw [degree_gate_paid_plan_support_eq,hPaint,hPaidRep,h0,h1] at H
    exact hExtra H
  refine ⟨x,I,hOrd,hxN,hAbsent,?_,hIm,hPaint,hTail,Prod.ext h0 h1⟩
  apply mem_filter.mpr
  refine ⟨mem_univ _,hI,?_,?_,?_⟩
  · simpa [h0,h1] using hRoot
  · change degreeGatePaintEdge (degreeAuxFill I) x∈G
    rw [hPaint]
    exact hC
  · rwa [hPaidRep]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

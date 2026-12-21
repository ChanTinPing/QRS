module

public import TrueFourCycleIndependentOffNativeMinimalDisjointNewTerminalBirth
public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualPaidPivot
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Retain the physical identity discarded by the single-chord
provider; a second old spoke is decoded against this same prefix. -/
def OffNativeActualPaidChordResult (N s : ℕ) (P : ℕ → Option (ℕ × Bool))
    (G : Graph) (U : Finset ℕ) (J : List ((ℕ×ℕ)×ℕ)) (root : ℕ×ℕ) (label : ℕ) (chord : Edge) (paidEdges : Finset Edge) : Prop :=
  ∃ (x : Edge) (I : DegreeGatePlanLabels N s),
    x.1<x.2 ∧ x.2<s+2 ∧ x∉degreeGateSlotTemplate (degreeGateSymbolicParents P s) ∧
    I∈degreeGatePaidPrefixRoster P x G ∧
    (univ.image fun i=>(I i).val)=U ∧
    ((List.range' 2 s).map (degreeAuxFill I))=(J.take s).map Prod.snd ∧
    degreeGatePairMap (degreeAuxFill I) (0,1)=root ∧
    (∃ z : (ℕ×ℕ)×ℕ, J[s]? = some z ∧ z.2=label ∧
      z.2 ∈ univ.image (fun i=>(I i).val)) ∧
    degreeGatePaintEdge (degreeAuxFill I) x=chord ∧
    degreeAuxPhysicalMotif (degreeGateSlotTemplate (degreeGateSymbolicParents P s)) I=paidEdges

theorem off_native_actual_paid_pivot_exact_chord (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (hUnique : degreeGateUniqueBirthTop C)
    (T : Finset Offer) (hT : degreeGateTyped C T) (G : Graph) (hG : ∀ t∈T,Eligible G t)
    (N : ℕ) (hRG : degreeGatePaintEdge C.φ (0,1) ∈ G)
    (e f : Edge) (he : e∈C.graph) (hf : f∈C.graph)
    (k : ℕ) (hK : k ≤ (degreeGateResourceAddress C hs e he).length)
    (hK' : k ≤ (degreeGateResourceAddress C hs f hf).length)
    (hCut : ∀ i,DegreeGateSharedIndex (degreeGateResourceAddress C hs e he)
      (degreeGateResourceAddress C hs f hf) i ↔ i < k) :
    let A := degreeGateAncestralBirths C hs e he
    let B := degreeGateAncestralBirths C hs f hf
    let L := A++B.drop k
    let V := degreeGateResourceAddress C hs e he
    let W := degreeGateResourceAddress C hs f hf
    let root := (C.φ 0,C.φ 1)
    let F := degreeGatePhysicalForkMergedTrace root V W k
    let D := degreeGatePhysicalForkCode root V W k hK
    let P := degreeGateForkPlan k (V.length-k) (W.length-k) D
    ∀ q∈L,
      let R := degreeGateBirthAgeIndices L q.c
      let Z := degreeGateRepeatSchedule L.length (L.idxOf q) R
      let J := degreeGateReindexTrace F Z
      let S := degreeGatePriorBirths L.toFinset q.c
      let U := degreeGateEdgeVertices (degreeGatePositiveSupport S)
      (∀ x∈U,C.φ x < N) → Set.InjOn C.φ ↑U → C.φ q.c ∈ U.image C.φ →
      ∀ a b : ℕ, a∈U → b∈U → a≠b → canonicalEdge (C.φ a) (C.φ b) ∈ G →
      canonicalEdge (C.φ a) (C.φ b) ∉
        (degreeGatePositiveSupport S).image (degreeGatePaintEdge C.φ) →
      OffNativeActualPaidChordResult N R.card (degreeGateReindexPlan P Z) G (U.image C.φ) J root (C.φ q.c)
        (canonicalEdge (C.φ a) (C.φ b)) ((degreeGatePositiveSupport S).image (degreeGatePaintEdge C.φ)) := by
  intro A B L V W root F D P q hq R Z J S U hN hInj hOld a b ha hb hab hEdge hExtra
  have hL : L.toFinset=A.toFinset∪B.toFinset :=
    degree_gate_chart_merged_toFinset C hs e f he hf k (fun i hi=>(hCut i).mpr hi)
  have hAgeom : A.toFinset⊆C.roster ∧ DegreeGateAncestral A.toFinset ∧ _ := degree_gate_ancestral_births_geom C hs e he
  have hA := hAgeom.1
  have hAAn := hAgeom.2.1
  have hBgeom : B.toFinset⊆C.roster ∧ DegreeGateAncestral B.toFinset ∧ _ := degree_gate_ancestral_births_geom C hs f hf
  have hB := hBgeom.1
  have hBAn := hBgeom.2.1
  have hMR : L.toFinset⊆C.roster := hL.symm ▸ union_subset hA hB
  have hAnc : DegreeGateAncestral L.toFinset := by
    rw [hL]
    intro t ht
    rw [degree_gate_union_positive_support]
    exact (mem_union.mp ht).elim (fun h=>mem_union_left _ (hAAn _ h)) (fun h=>mem_union_right _ (hBAn _ h))
  have hUs : U = insert 0 (insert 1 (S.image Offer.c)) :=
    degree_gate_ancestral_vertices_eq _ (degree_gate_prior_ancestral _ hAnc q.c)
  have hUM (t : Offer) (ht : t∈L) (hAge : t.c < q.c) : t.c∈U := by
    rw [hUs]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨List.mem_toFinset.mpr ht,hAge⟩)))
  have hU0 : 0∈U := by rw [hUs]; simp
  have hU1 : 1∈U := by rw [hUs]; simp
  have hRecord := fun i => degree_gate_chart_merged_record C hs T hT e f he hf k i
  have hShort (i : ℕ) (t : Offer) (ht : L[i]?=some t) :
      ∃ z : (ℕ×ℕ)×ℕ, F[i]?=some z ∧ z.2=C.φ t.c := by
    obtain ⟨z,hz,hz',_⟩ := hRecord i t ht
    exact ⟨z,hz,hz'⟩
  let K := C.φ 0 :: C.φ 1 :: (J.take R.card).map Prod.snd
  have hKInj : K.Nodup := degree_gate_repeat_prefix_labels_nodup L F q C.φ hShort
    (degree_gate_chart_merged_ancestry_nodup C hs e f he hf k (fun i hi=>(hCut i).mp hi))
    (fun x hx y hy hx' hy' H => hUnique _ (hMR (List.mem_toFinset.mpr hx)) _
      (hMR (List.mem_toFinset.mpr hy)) (hInj (hUM x hx hx') (hUM y hy hy') H))
    (fun H => (by decide : 0≠1) (hInj hU0 hU1 H))
    (fun x hx hAge => ⟨fun H => by have h := hInj (hUM x hx hAge) hU0 H; have ha:=x.ab; have hb:=x.bc; omega,
      fun H => by have h := hInj (hUM x hx hAge) hU1 H; have ha:=x.ab; have hb:=x.bc; omega⟩)
  have hGeom := degree_gate_repeat_prefix_record_geometry L F q C.φ hRecord
  have hV := hGeom.1
  have hE := hGeom.2
  have hKSet : K.toFinset = U.image C.φ := by
    simp only [K,List.toFinset_cons]
    change ((J.take R.card).map Prod.snd).toFinset = (S.image Offer.c).image C.φ at hV
    rw [hV,hUs,Finset.image_insert,Finset.image_insert]
  have hLive (z : (ℕ×ℕ)×ℕ) (hz : z ∈ J.take R.card) :
      canonicalEdge z.1.1 z.2 ∈ G ∧ canonicalEdge z.1.2 z.2 ∈ G := by
    obtain ⟨i,t,ht,_,hzF⟩ := (degree_gate_repeat_prefix_record_mem L F q C.φ hRecord z).mp hz
    obtain ⟨w,hw,_,hW⟩ := hRecord i t ht
    have hEq := Option.some.inj (hzF.symm.trans hw)
    subst w
    have hTR := hMR (List.mem_toFinset.mpr (List.mem_iff_getElem?.mpr ⟨i,ht⟩))
    have H : ∀ x ∈ ({canonicalEdge z.1.1 z.2,canonicalEdge z.1.2 z.2} : Finset Edge),x∈G := by
      rw [hW]
      intro x hx
      apply eligible_iff_edges.mp (hG (C.physical t) (hT t hTR))
      have hPaint := C.label t hTR
      rw [← List.mem_toFinset,← hPaint]
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      refine mem_image_of_mem _ ?_
      simp [degreeGateSpokes] at hy
      rcases hy with rfl|rfl <;> simp [Offer.edges]
    exact ⟨H _ (by simp),H _ (by simp)⟩
  have hReplay := degree_gate_actual_repeat_order_replays C hs T hT e f he hf k hK hK' hCut q hq
  have hS : R.card ≤ J.length := by
    change R.card ≤ (degreeGateReindexTrace F Z).length
    simp [degreeGateReindexTrace,Z,degreeGateRepeatSchedule]
  have hIn (i : ℕ) (hi : i∈U) : C.φ i∈K := List.mem_toFinset.mp (hKSet.symm ▸ mem_image_of_mem _ hi)
  have hOut : canonicalEdge (C.φ a) (C.φ b) ∉
      insert (canonicalEdge (C.φ 0) (C.φ 1)) (degreeGateRealTraceEdges (J.take R.card)) := by
    change degreeGateRealTraceEdges (J.take R.card) = (S.biUnion degreeGateSpokes).image (degreeGatePaintEdge C.φ) at hE
    rw [hE]
    rw [degree_gate_positive_support_shape,Finset.image_insert] at hExtra
    exact hExtra
  have hPaid : ∃ x : Edge, ∃ I : DegreeGatePlanLabels N R.card,
      x.1 < x.2 ∧ x.2 < R.card+2 ∧
      x ∉ degreeGateSlotTemplate (degreeGateSymbolicParents (degreeGateReindexPlan P Z) R.card) ∧
      I ∈ degreeGatePaidPrefixRoster (degreeGateReindexPlan P Z) x G ∧
      (univ.image fun i => (I i).val) = K.toFinset ∧
      degreeGatePaintEdge (degreeAuxFill I) x = canonicalEdge (C.φ a) (C.φ b) ∧
      ((List.range' 2 R.card).map (degreeAuxFill I))=(J.take R.card).map Prod.snd ∧
      degreeGatePairMap (degreeAuxFill I) (0,1)=root :=
    degree_gate_replayed_paid_prefix N R.card (C.φ 0) (C.φ 1) G
      (degreeGateReindexPlan P Z) J hReplay hS hRG hKInj
      (fun i hi => by obtain ⟨j,hj,rfl⟩ := mem_image.mp (hKSet ▸ List.mem_toFinset.mpr hi); exact hN j hj)
      hLive _ _ (hIn a ha) (hIn b hb) (fun H => hab (hInj ha hb H)) hEdge hOut
  let x := hPaid.choose
  let I := hPaid.choose_spec.choose
  have hP := hPaid.choose_spec.choose_spec
  have hEq : (univ.image fun i=>(I i).val)=U.image C.φ := hP.2.2.2.2.1.trans hKSet
  have hQ := hShort (L.idxOf q) q (List.getElem?_idxOf hq)
  let z := hQ.choose
  have hz := hQ.choose_spec.1
  have hz' := hQ.choose_spec.2
  have hzJ : J[R.card]? = some z := by
    change (Z.map fun i => F[i]?.getD ((0,0),0))[R.card]?=some z
    rw [List.getElem?_map, degree_gate_repeat_schedule_pivot]
    change some (F[L.idxOf q]?.getD ((0,0),0))=some z
    change F[L.idxOf q]? = some z at hz
    simp [hz]
  have hPrefix : degreeGateHostPlanReplay root (degreeGateReindexPlan P Z)
      ((List.range' 2 R.card).map (degreeAuxFill I))=J.take R.card := by
    rw [hP.2.2.2.2.2.2.1]
    have HH := degree_gate_host_plan_replay_take root (degreeGateReindexPlan P Z) (J.map Prod.snd) R.card
    rw [hReplay,←List.map_take] at HH
    exact HH.symm
  have hOrdinary :
      degreeAuxPhysicalMotif
        (degreeGateSlotTemplate (degreeGateSymbolicParents (degreeGateReindexPlan P Z) R.card)) I =
      (degreeGatePositiveSupport S).image (degreeGatePaintEdge C.φ) := by
    rw [degree_gate_paid_plan_support_eq,hP.2.2.2.2.2.2.2,hPrefix]
    have h0 : degreeAuxFill I 0 = C.φ 0 := congrArg Prod.fst hP.2.2.2.2.2.2.2
    have h1 : degreeAuxFill I 1 = C.φ 1 := congrArg Prod.snd hP.2.2.2.2.2.2.2
    rw [h0,h1]
    change insert (canonicalEdge (C.φ 0) (C.φ 1)) (degreeGateRealTraceEdges (J.take R.card)) = _
    change degreeGateRealTraceEdges (J.take R.card) = (S.biUnion degreeGateSpokes).image (degreeGatePaintEdge C.φ) at hE
    rw [hE,degree_gate_positive_support_shape,Finset.image_insert]
    rfl
  exact ⟨x,I,hP.1,hP.2.1,hP.2.2.1,hP.2.2.2.1,hEq,hP.2.2.2.2.2.2.1,
    hP.2.2.2.2.2.2.2,⟨z,hzJ,hz',by rwa [hz',hEq]⟩,hP.2.2.2.2.2.1,hOrdinary⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

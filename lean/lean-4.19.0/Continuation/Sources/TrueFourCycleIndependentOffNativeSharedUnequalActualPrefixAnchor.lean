module

public import TrueFourCycleIndependentOffNativeSharedUnequalAtlasBits
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem off_native_atlas_arm_top_nondecrease (C : DegreeGateCoverChart)
    (s f : Edge) (W : List (Offer×Edge)) (hW : OffShortAtlasArm C s W f) :
    s.2≤f.2 := by
  induction hW with
  | empty => exact le_rfl
  | step ht hc hTail ih =>
    exact (degree_gate_tree_parent_decreases C _ _ ht hc).2.le.trans ih

/-- A paid common ancestor in a literal address prefix has already
been born at that prefix resource. The actual child is decoded from
the same chronology, not chosen from another labelled chart. -/
theorem off_native_atlas_ancestor_top_le_prefix (C : DegreeGateCoverChart)
    (hs : DegreeGateTreeChart C) (s : Edge) (hs₀ : s∈C.graph)
    (t : Offer) (ht : t∈C.roster)
    (h : DegreeGateStrictCone (degreeGateOfferAddress C hs t ht)
      (degreeGateResourceAddress C hs s hs₀)) : t.c≤s.2 := by
  obtain ⟨r,R,hR⟩ := h
  let P := (degreeGateOfferAddress C hs t ht).1
  let τ := C.physical t
  have hAddr : degreeGateResourceAddress C hs s hs₀=(P++[(τ,r)])++R := by
    simpa only [P,τ,degreeGateOfferAddress,List.append_assoc,List.singleton_append] using hR.symm
  obtain ⟨g,hg,hA,W,hW,_⟩ := off_short_actual_atlas_prefix_resource C hs (P++[(τ,r)]) R s hs₀ hAddr
  have hg0 : g≠(0,1) := by
    intro hg'
    subst g
    rw [degree_gate_resource_address_root] at hA
    have hLen := congrArg List.length hA
    simp at hLen
  let u := degreeGateBirthOf hs g hg hg0
  have hu := degree_gate_birth_of_spec hs g hg hg0
  have hParent := (degree_gate_tree_parent_decreases C g u hu.1 hu.2).1
  rw [degree_gate_resource_address_step C hs g hg hg0] at hA
  change degreeGateResourceAddress C hs (degreeGateBirthParent u) hParent++
    [(C.physical u,degreeGatePaintEdge C.φ g)]=P++[(τ,r)] at hA
  have hLast : (C.physical u,degreeGatePaintEdge C.φ g)=(τ,r) := by
    simpa using congrArg List.getLast? hA
  rw [hLast] at hA
  have hU : degreeGateOfferAddress C hs u hu.1=(P,τ) :=
    Prod.ext (List.append_cancel_right hA) (congrArg Prod.fst hLast)
  have htU := degree_gate_offer_address_injective C hs u t hu.1 ht hU
  have hTop := degree_gate_child_top u g hu.2
  rw [htU] at hTop
  exact hTop.symm.le.trans (off_native_atlas_arm_top_nondecrease C g s W hW)

/-- If an ancestor index precedes a raw prefix length, it is
an ancestor in that prefix, with the mark retained at that index. -/
theorem off_native_ancestor_at_prefix {V P W : DegreeGateWord} (hVW : V=P++W)
    (i : Fin V.length) (hi : i.val<P.length) :
    degreeGateAncestorAt V i=degreeGateAncestorAt P ⟨i.val,hi⟩ := by
  subst V
  unfold degreeGateAncestorAt
  apply Prod.ext
  · simp [List.take_append,Nat.sub_eq_zero_of_le hi.le,hi.le]
  · simp [List.getElem_append_left,hi]

/-- An actual endpoint carried by both final focuses belongs to
both common-trunk exit resources. The outgoing children may differ,
so use their separate literal prefixes, both of shared length k. -/
theorem off_native_shared_anchor_actual_prefix_top
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (hUnique : ∀ t∈C.roster,∀ u∈C.roster,t.c=u.c→t=u)
    (e f s t : Edge) (he : e∈C.graph) (hf : f∈C.graph)
    (hs₀ : s∈C.graph) (ht₀ : t∈C.graph)
    (A B : DegreeGateWord) (k x : ℕ)
    (hE : degreeGateResourceAddress C hs e he=degreeGateResourceAddress C hs s hs₀++A)
    (hF : degreeGateResourceAddress C hs f hf=degreeGateResourceAddress C hs t ht₀++B)
    (hLenS : (degreeGateResourceAddress C hs s hs₀).length=k)
    (hLenT : (degreeGateResourceAddress C hs t ht₀).length=k)
    (hCut : ∀ j,DegreeGateSharedIndex (degreeGateResourceAddress C hs e he)
      (degreeGateResourceAddress C hs f hf) j↔j<k)
    (hxe : x∈offExposeEndpoints e) (hxf : x∈offExposeEndpoints f) :
    x≤s.2 ∧ x≤t.2 := by
  have hS : 1≤s.2 := by have H := (C.ord s hs₀).1; omega
  have hT : 1≤t.2 := by have H := (C.ord t ht₀).1; omega
  rcases off_short_actual_endpoint_birth_on_spine C hs e he x hxe with hx|⟨r,hr,hxR⟩
  · exact ⟨hx.trans hS,hx.trans hT⟩
  rcases off_short_actual_endpoint_birth_on_spine C hs f hf x hxf with hx|⟨q,hq,hxQ⟩
  · exact ⟨hx.trans hS,hx.trans hT⟩
  have hrR := (degree_gate_ancestral_births_geom C hs e he).1 (List.mem_toFinset.mpr hr)
  have hqR := (degree_gate_ancestral_births_geom C hs f hf).1 (List.mem_toFinset.mpr hq)
  have hRQ := hUnique r hrR q hqR (hxR.trans hxQ.symm)
  subst q
  obtain ⟨j,hShared,hIndex⟩ := off_short_actual_common_formal_birth_shared_index C hs e f he hf r hrR hr hq
  have hj := (hCut j).mp hShared
  have hCone := off_short_ancestral_birth_is_strict_cone C hs e he r hrR hr
  obtain ⟨i,hi⟩ := (degree_gate_ancestor_at_all _ _).mp hCone
  have hiJ : i.val=j := by
    have hI := congrArg (fun z : DegreeGateWordOffer=>z.1.length) hi
    dsimp only at hI
    rwa [degree_gate_ancestor_at_length, hIndex] at hI
  have hiS : i.val<(degreeGateResourceAddress C hs s hs₀).length := by omega
  have hiT : i.val<(degreeGateResourceAddress C hs t ht₀).length := by omega
  have hiF : i.val<(degreeGateResourceAddress C hs f hf).length := by
    rw [hF,List.length_append]; omega
  have hShared' := hShared
  rw [←hiJ] at hShared'
  obtain ⟨_,_,hCommon⟩ := hShared'
  have hmS := off_native_ancestor_at_prefix hE i hiS
  have hmT := off_native_ancestor_at_prefix hF ⟨i.val,hiF⟩ hiT
  have hmT' := hmT.symm.trans (hCommon.symm.trans hi)
  have h₁ := off_native_atlas_ancestor_top_le_prefix C hs s hs₀ r hrR
    ((degree_gate_ancestor_at_all _ _).mpr ⟨⟨i.val,hiS⟩,hmS.symm.trans hi⟩)
  have h₂ := off_native_atlas_ancestor_top_le_prefix C hs t ht₀ r hrR
    ((degree_gate_ancestor_at_all _ _).mpr ⟨⟨i.val,hiT⟩,hmT'⟩)
  exact ⟨hxR.symm.trans_le h₁,hxR.symm.trans_le h₂⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkPhysicalTips
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

private theorem off_native_inj_on_painted_nodup (φ : ℕ→ℕ) (V : List ℕ)
    (h : (V.map φ).Nodup) : Set.InjOn φ ↑V.toFinset := by
  intro x hx y hy he
  obtain ⟨i,hi,hx'⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
  obtain ⟨j,hj,hy'⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hy)
  have hi' : i<(V.map φ).length := by simpa using hi
  have hj' : j<(V.map φ).length := by simpa using hj
  have hEq : (V.map φ)[i]'hi'=(V.map φ)[j]'hj' := by simpa only [List.getElem_map,hx',hy'] using he
  have hIndex : (⟨i,hi'⟩ : Fin (V.map φ).length)=⟨j,hj'⟩ :=
    List.nodup_iff_injective_getElem.mp h hEq
  have hIJ : i=j := congrArg Fin.val hIndex
  subst j
  exact hx'.symm.trans hy'

set_option maxHeartbeats 800000 in
/-- The reverse graft meets the *same* formal clean predicate used
by the actual selector. Its full formal support is just the two
root labels and both birth lists, so clean physical tips imply
injectivity without assuming a separate clean chart. -/
theorem off_native_true_root_raw_graft_is_clean
    (N d a b : ℕ) (G : Graph) (base : Offer)
    (r : DegreeGateHostMarkedObject) (hr : r∈degreeGateNativeMarkedSector N d a b 0 G)
    (x s : ℕ) (A B : List ℕ) (hRoot : r.1=edge x s)
    (hA : OffShortAliasRimTrace x s A r.2.1.1) (hB : OffShortAliasRimTrace x s B r.2.1.2)
    (hND : (x::s::A++B).Nodup) (hNonnested : offShortTrueNonnested r.2.2 r.2.1.1 r.2.1.2) :
    r∈offNativeTrueRootForkAnyLength N d a b G base := by
  let T := liveProposals (physicalCompleteOffers N) G
  let C := degreeGateLayers T (degreeGateCoverStart r.1.1 r.1.2 base) d
  let hs := degree_gate_tree_layers T _ (degree_gate_tree_start r.1.1 r.1.2 base) d
  let K := offNativeSelectedMarkLift N d a b 0 G base r hr
  let E := (C.live K.t K.ht).1
  let F := (C.live K.u K.hu).1
  let X := degreeGateAncestralBirths C hs (degreeGateBirthParent K.t) E
  let Y := degreeGateAncestralBirths C hs (degreeGateBirthParent K.u) F
  let U := offShortFormalPairSupport C hs K.t K.u K.ht K.hu
  have hTyped : degreeGateTyped C T := degree_gate_layers_typed (degreeGateCoverStart r.1.1 r.1.2 base)
    T (by simp [degreeGateTyped,degreeGateCoverStart]) d
  have hV : degreeGateResourceAddress C hs (degreeGateBirthParent K.t) E = r.2.1.1 :=
    congrArg Prod.fst K.addrLeft
  have hW : degreeGateResourceAddress C hs (degreeGateBirthParent K.u) F = r.2.1.2 :=
    congrArg Prod.fst K.addrRight
  have hExt := degree_gate_layers_extends (degreeGateCoverStart r.1.1 r.1.2 base) T (Nat.zero_le d)
  have h0 : C.φ 0=r.1.1 := hExt.φ_eq 0 (show 0 < 2 by decide)
  have h1 : C.φ 1=r.1.2 := hExt.φ_eq 1 (show 1 < 2 by decide)
  have hPair : (C.φ 0,C.φ 1)=r.1 := Prod.ext h0 h1
  have hPaint : degreeGatePaintEdge C.φ (0,1)=degreeGateOrderedState r.1 := by
    change canonicalEdge (C.φ 0) (C.φ 1)=degreeGateOrderedState r.1
    rw [h0,h1]
    rfl
  have hOrder : degreeGateOrderedState r.1=r.1 := by
    rw [hRoot]
    change (min (min x s) (max x s),max (min x s) (max x s))=(min x s,max x s)
    rw [min_eq_left (min_le_max),max_eq_right (min_le_max)]
  have hAllowedV := degree_gate_address_allowed C hs T hTyped (degreeGateBirthParent K.t) E
  have hAllowedW := degree_gate_address_allowed C hs T hTyped (degreeGateBirthParent K.u) F
  have hTipsV := degree_gate_address_oriented_birth_labels C hs T hTyped (degreeGateBirthParent K.t) E
  have hTipsW := degree_gate_address_oriented_birth_labels C hs T hTyped (degreeGateBirthParent K.u) F
  have hNDt := List.nodup_cons.mp hND
  have hNDs := List.nodup_cons.mp hNDt.2
  have hNDa : (s::A).Nodup := List.nodup_cons.mpr
    ⟨fun h=>hNDs.1 (List.mem_append_left _ h),(List.nodup_append'.mp hNDs.2).1⟩
  have hNDb : (s::B).Nodup := List.nodup_cons.mpr
    ⟨fun h=>hNDs.1 (List.mem_append_right _ h),(List.nodup_append'.mp hNDs.2).2.1⟩
  have hxA : x∉s::A := by
    intro h
    rcases List.mem_cons.mp h with rfl|h
    · exact hNDt.1 List.mem_cons_self
    · exact hNDt.1 (List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have hxB : x∉s::B := by
    intro h
    rcases List.mem_cons.mp h with rfl|h
    · exact hNDt.1 List.mem_cons_self
    · exact hNDt.1 (List.mem_cons_of_mem _ (List.mem_append_right _ h))
  have hXA : X.map (fun t=>C.φ t.c)=A := by
    have hR := off_native_root_link_rim_reads_tips x s A r.2.1.1 hA hNDa hxA
    have hOK : degreeGateAllowedWord T (degreeGateOrderedState r.1) none r.2.1.1 := by
      rw [←hPaint,←hV]
      exact hAllowedV
    have hEq := off_native_root_raw_tips_oriented T r.1 none r.2.1.1 hOK
    rw [hOrder] at hEq
    change (degreeGateOrientedWords (C.φ 0,C.φ 1)
      (degreeGateResourceAddress C hs (degreeGateBirthParent K.t) E)).map Prod.fst=X.map _ at hTipsV
    rw [hPair,hV] at hTipsV
    exact hTipsV.symm.trans (hEq.trans (by rw [hRoot,hR]))
  have hYB : Y.map (fun t=>C.φ t.c)=B := by
    have hR := off_native_root_link_rim_reads_tips x s B r.2.1.2 hB hNDb hxB
    have hOK : degreeGateAllowedWord T (degreeGateOrderedState r.1) none r.2.1.2 := by
      rw [←hPaint,←hW]
      exact hAllowedW
    have hEq := off_native_root_raw_tips_oriented T r.1 none r.2.1.2 hOK
    rw [hOrder] at hEq
    change (degreeGateOrientedWords (C.φ 0,C.φ 1)
      (degreeGateResourceAddress C hs (degreeGateBirthParent K.u) F)).map Prod.fst=Y.map _ at hTipsW
    rw [hPair,hW] at hTipsW
    exact hTipsW.symm.trans (hEq.trans (by rw [hRoot,hR]))
  let Z := 0::1::(X++Y).map Offer.c
  have hXY : (((X++Y).map Offer.c).map C.φ)=A++B := by
    rw [List.map_map,List.map_append]
    change X.map (fun t=>C.φ t.c) ++ Y.map (fun t=>C.φ t.c)=A++B
    rw [hXA,hYB]
  have hNZ : (Z.map C.φ).Nodup := by
    change (C.φ 0 :: C.φ 1 :: ((X++Y).map Offer.c).map C.φ).Nodup
    rw [h0,h1,hXY,hRoot]
    rcases le_total x s with h|h
    · simpa [edge,min_eq_left h,max_eq_right h] using hND
    · have hNDswap : (s::x::A++B).Nodup := by
        obtain ⟨hx,hTail⟩ := List.nodup_cons.mp hND
        obtain ⟨hs,hND⟩ := List.nodup_cons.mp hTail
        exact List.nodup_cons.mpr ⟨by
          intro hm
          rcases List.mem_cons.mp hm with he|hm
          · exact hx (List.mem_cons.mpr (Or.inl he.symm))
          · exact hs hm,
          List.nodup_cons.mpr ⟨fun hx'=>hx (List.mem_cons_of_mem _ hx'),hND⟩⟩
      simpa [edge,min_eq_right h,max_eq_left h] using hNDswap
  have hSet : Z.toFinset=U := by
    change Z.toFinset=degreeGateEdgeVertices (degreeGatePositiveSupport (X.toFinset∪Y.toFinset))
    rw [degree_gate_ancestral_vertices_eq _
      (degree_gate_two_mark_positive_ancestry C hs K.t K.u K.ht K.hu).2.1]
    ext u
    simp only [Z,X,Y,List.toFinset_cons,Finset.mem_insert,Finset.mem_image,Finset.mem_union,
      List.mem_toFinset,List.mem_map,List.mem_append]
  have hInj : Set.InjOn C.φ (↑U : Set ℕ) := by
    rw [←hSet]
    exact off_native_inj_on_painted_nodup C.φ Z hNZ
  unfold offNativeTrueRootForkAnyLength offShortTrueRootForkRoster
  refine Finset.mem_map.mpr ⟨⟨r,hr⟩,Finset.mem_filter.mpr ⟨mem_attach _ _,?_⟩,rfl⟩
  change a ≤ max a b ∧ b ≤ max a b ∧ offShortTrueNonnested r.2.2 r.2.1.1 r.2.1.2 ∧
    Set.InjOn C.φ (↑U : Set ℕ)
  exact ⟨le_max_left _ _,le_max_right _ _,hNonnested,hInj⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

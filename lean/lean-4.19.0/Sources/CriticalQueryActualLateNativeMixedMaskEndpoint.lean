module

public import CriticalQueryActualLateNativeMixedMaskRelative
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Reference Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem native_mask_triangle_count_by_edge_footprint (R : Finset V) (M S : Finset (Finset V))
    (hS : S⊆triangleRoster R) (hFoot : ∀ t∈S,∃ e∈M,e∈triangleMask t) :
    S.card≤M.card*R.card := by
  classical
  let W := fun e : Finset V=>R.image (fun x=>insert x e)
  have hK : S⊆M.biUnion W := by
    intro t htS
    obtain ⟨e,heM,het⟩ := hFoot t htS
    have ht := hS htS
    obtain ⟨hes,hec⟩ := mem_powersetCard.mp het
    have hc := (mem_powersetCard.mp ht).2
    have hc1 : (t\e).card=1 := by rw [card_sdiff_of_subset hes,hc,hec]
    obtain ⟨u,hu⟩ := card_eq_one.mp hc1
    have he1 : insert u e=t := by
      have he1 := sdiff_union_of_subset hes
      rw [hu] at he1
      rw [←he1]
      ext v
      simp
    have huT : u∈t := (mem_sdiff.mp (by rw [hu]; simp)).1
    have huR := (mem_powersetCard.mp ht).1 huT
    exact mem_biUnion.mpr ⟨e,heM,mem_image.mpr ⟨u,huR,he1⟩⟩
  calc
    _ ≤ (M.biUnion W).card := card_le_card hK
    _ ≤ ∑ e∈M,(W e).card := card_biUnion_le
    _ ≤ ∑ _e∈M,R.card := sum_le_sum (fun e _=>card_image_le)
    _ = _ := by simp

omit [Fintype V] in
theorem native_mixed_triangles_count_le (R : Finset V) (M : Finset (Finset V)) :
    (nativeMixedMaskTriangleRoster R M).card≤M.card*R.card := by
  apply native_mask_triangle_count_by_edge_footprint R M _ (filter_subset _ _)
  intro t ht
  obtain ⟨e,he⟩ := not_disjoint_iff_nonempty_inter.mp (mem_filter.mp ht).2.1
  exact ⟨e,(mem_inter.mp he).2,(mem_inter.mp he).1⟩

omit [Fintype V] in
theorem native_mixed_triangles_count_le_hidden (R : Finset V) (M : Finset (Finset V)) :
    (nativeMixedMaskTriangleRoster R M).card≤(R.powersetCard 2\M).card*R.card := by
  apply native_mask_triangle_count_by_edge_footprint R _ _ (filter_subset _ _)
  intro t ht
  obtain ⟨e,he,hM⟩ := not_subset.mp (mem_filter.mp ht).2.2
  have he' : e∈R.powersetCard 2 := mem_powersetCard.mpr
    ⟨(mem_powersetCard.mp he).1.trans (mem_powersetCard.mp (mem_filter.mp ht).1).1,(mem_powersetCard.mp he).2⟩
  exact ⟨e,mem_sdiff.mpr ⟨he',hM⟩,he⟩

theorem native_masked_reference_visible_tf_mixed_tv
    (R : Finset V) (M : Finset (Finset V)) (q : ℝ) (hq : 0<q) (h1 : q<1) :
    let P := criticalReferenceTFLaw R q hq h1
    let A := bitField (E:=↥M) q hq.le h1.le
    ∃ hA : 0<eventProb A (nativeVisibleMaskGood R M),
      EventTVBound (mapLaw P (fun x (i : ↥M)=>x i.val)).mass
        (nativeVetoNormalizedLaw A (nativeVisibleMaskGood R M) hA).mass
        (√(Real.exp (nativeMixedMaskExponent R M q)-1)/2) := by
  classical
  dsimp only
  let A := bitField (E:=↥M) q hq.le h1.le
  let B := bitField (E:={e : Finset V // e∉M}) q hq.le h1.le
  let C := nativeMaskedOkBool R M
  let Q := nativeVisibleMaskGood R M
  let μ := oneReplica A B C
  let J := nativeMixedMaskExponent R M q
  let E := μ^2*(Real.exp J-1)
  have hA : 0<eventProb A Q := native_visible_constraints_positive R M q hq h1
  have hμ : 0<μ := by
    unfold μ A B C
    rw [native_one_replica_masked_reference]
    exact (pow_pos (sub_pos.mpr (pow_lt_one₀ hq.le h1 (by norm_num))) _).trans_le
      (native_mask_relative_one_lower R q hq.le h1)
  have h := native_mixed_mask_normalizers R M q hq.le h1
  have hc : twoReplicas A B C*eventProb A Q≤μ^2+E := by
    apply h.trans_eq
    unfold E J μ
    ring
  refine ⟨hA,?_⟩
  have hTV := native_masked_conditioning_two_replicas A B C Q hA hμ
    (native_full_veto_implies_visible_mask R M) E hc
  have hm : (mapLaw (criticalReferenceTFLaw R q hq h1) (fun x (i : ↥M)=>x i.val)).mass=
      tiltedMass A (completion B C) :=
    native_masked_reference_projection_exact R M q hq.le h1.le
  rw [hm]
  have he : E/μ^2=Real.exp J-1 := by unfold E; rw [mul_div_cancel_left₀ _ (sq_pos_of_pos hμ).ne']
  change EventTVBound (tiltedMass A (completion B C)) (nativeVetoNormalizedLaw A Q hA).mass
    (√(E/μ^2)/2) at hTV
  rwa [he] at hTV

theorem native_tf_reference_adjacency_mask_mixed
    (k : ℕ) (M : Finset (Finset (Fin k)))
    (hM : M⊆(univ : Finset (Fin k)).powersetCard 2)
    (q : ℝ) (hq : 0<q) (h1 : q<1) :
    let S : Finset (Fin k) := univ
    let A := bitField (E:=↥M) q hq.le h1.le
    ∃ hA : 0<eventProb A (nativeVisibleMaskGood S M),
      EventTVBound (mapLaw (nativeERResidualOrdinalLaw k q hq h1) (nativeAdjacencyMaskProjection M)).mass
        (nativeVetoNormalizedLaw A (nativeVisibleMaskGood S M) hA).mass
        (√(Real.exp (nativeMixedMaskExponent S M q)-1)/2) := by
  dsimp only
  obtain ⟨hA,hTV⟩ := native_masked_reference_visible_tf_mixed_tv (univ : Finset (Fin k)) M q hq h1
  refine ⟨hA,?_⟩
  have hEq : mapLaw (nativeERResidualOrdinalLaw k q hq h1) (nativeAdjacencyMaskProjection M)=
      mapLaw (criticalReferenceTFLaw univ q hq h1) (fun x (e : ↥M)=>x e.val) := by
    unfold nativeERResidualOrdinalLaw
    rw [map_comp_law]
    congr 1
    funext x
    exact native_adjacency_mask_ref_bits_exact k M hM x
  rwa [hEq]

#print axioms native_mixed_triangles_count_le
#print axioms native_tf_reference_adjacency_mask_mixed
end
end JSP960.CriticalQuery.FixedSample

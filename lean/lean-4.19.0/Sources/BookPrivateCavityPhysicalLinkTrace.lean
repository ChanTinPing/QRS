module

public import BookPrivateCavityLinkTrace
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open scoped BigOperators

section Finite
variable {R Y : Type*} [Fintype R] [Fintype Y] [DecidableEq Y]

noncomputable def starUnitVector (l r : R → Y) (x : Y) : EuclideanSpace ℝ R :=
  resourceEuclidean (fun e => (Real.sqrt (incidenceDegree l r x))⁻¹ * starMark l r x e)

omit [Fintype R] [Fintype Y] in
theorem starMark_sq (l r : R → Y) (x : Y) (e : R) :
    starMark l r x e^2 = starMark l r x e := by
  unfold starMark
  split <;> norm_num

omit [Fintype Y] in
theorem starUnitVector_norm (l r : R → Y) (x : Y) (hno : ∀ e, l e ≠ r e)
    (hdeg : 0 < incidenceDegree l r x) :
    ‖starUnitVector l r x‖ = 1 := by
  have hn : ‖starUnitVector l r x‖^2 = 1 := by
    rw [euclidean_norm_sq]
    simp only [starUnitVector,resourceEuclidean_coord,mul_pow,inv_pow,
      Real.sq_sqrt hdeg.le,starMark_sq, ← Finset.mul_sum]
    simp_rw [starMark_eq_add l r hno]
    change (incidenceDegree l r x)⁻¹ * incidenceDegree l r x = 1
    exact inv_mul_cancel₀ hdeg.ne'
  nlinarith [norm_nonneg (starUnitVector l r x)]

omit [Fintype Y] in
theorem starUnitVector_projection (l r : R → Y) (x : Y)
    (hdeg : 0 < incidenceDegree l r x) :
    averageProjection (starUnitVector l r x) = resourceOpEuclidean (maxStarMean l r x) := by
  ext f e
  simp only [averageProjection_apply, starUnitVector, PiLp.smul_apply,PiLp.inner_apply,
    resourceEuclidean_coord,RCLike.inner_apply,RCLike.conj_to_real,smul_eq_mul,
    resourceOpEuclidean,AlgHom.coe_mk,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,
    ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    maxStarMean_coord,resourceEuclidean_symm_coord]
  have hInv : (Real.sqrt (incidenceDegree l r x))⁻¹ *
      (Real.sqrt (incidenceDegree l r x))⁻¹ = (incidenceDegree l r x)⁻¹ := by
    rw [← pow_two, inv_pow, Real.sq_sqrt hdeg.le]
  calc
    _ = (Real.sqrt (incidenceDegree l r x))⁻¹ *
        (∑ i, starMark l r x i * f i) *
        ((Real.sqrt (incidenceDegree l r x))⁻¹ * starMark l r x e) := by
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [show (Real.sqrt (incidenceDegree l r x))⁻¹ *
        (∑ i, starMark l r x i * f i) *
        ((Real.sqrt (incidenceDegree l r x))⁻¹ * starMark l r x e) =
        (Real.sqrt (incidenceDegree l r x))⁻¹ *
        (Real.sqrt (incidenceDegree l r x))⁻¹ *
        (∑ i, starMark l r x i * f i) * starMark l r x e by ring, hInv]
      ring

noncomputable def localLinkOp (C : (R → ℝ) →L[ℝ] (R → ℝ)) (l r : R → Y) (x : Y) : EucOp R :=
  (starMask l r x).comp ((resourceOpEuclidean C).comp (starMask l r x))

omit [Fintype Y] in
theorem local_link_of_trace [DecidableEq R]
    (C : (R → ℝ) →L[ℝ] (R → ℝ)) (l r : R → Y) (x : Y)
    (hno : ∀ e, l e ≠ r e) (hdeg : 0 < incidenceDegree l r x)
    (hSym : cavitySymmetric (localLinkOp C l r x)) (j : ℕ) {H η β : ℝ}
    (hH : 0 ≤ H) (hη : 0 ≤ η) (hβ : 0 ≤ β)
    (hNorm : ‖localLinkOp C l r x‖ ≤ H)
    (hApprox : ‖localLinkOp C l r x (starUnitVector l r x) - starUnitVector l r x‖ ≤ η)
    (hTrace : cavityTrace ((localLinkOp C l r x)^(2^(j+1))) ≤
      (max 0 (1 - η*(∑ i ∈ Finset.range (2^j),H^i)))^2 + β^(2^(j+1))) :
    ‖localLinkDiscrepancy C l r x‖ ≤ η + β := by
  have h := centered_norm_of_trace_drift (localLinkOp C l r x) hSym (starUnitVector l r x)
    (starUnitVector_norm l r x hno hdeg) j hH hη hβ hNorm hApprox hTrace
  rw [starUnitVector_projection l r x hdeg] at h
  exact h

end Finite


section Physical
open scoped BigOperators

noncomputable local instance : DecidableEq Offer := Classical.decEq _

noncomputable def triangleBlock (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (a : CutFace os) :
    (CutEdge g → ℝ) →L[ℝ] (CutEdge g → ℝ) :=
  ContinuousLinearMap.pi (fun e => if e ∈ physicalFace g os hw a then
    ∑ f ∈ (physicalFace g os hw a).erase e, projReal f else 0)

theorem triangleBlock_coord (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (a : CutFace os) (z : CutEdge g → ℝ) (e : CutEdge g) :
    triangleBlock g os hw a z e = if e ∈ physicalFace g os hw a then
      ∑ f ∈ (physicalFace g os hw a).erase e, z f else 0 := by
  simp only [triangleBlock, ContinuousLinearMap.pi_apply]
  split <;> simp [sum_apply]

theorem physicalTransition_by_triangles (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (D : ℝ) :
    physicalTransition g os hw D = D⁻¹ • ∑ a : CutFace os, triangleBlock g os hw a := by
  let C := physicalCatalog g os hw
  let A := C.toPrivateIncidence (cutCatalog_incidence _ _ _)
  ext z e
  change A.transition D z e = _
  rw [A.transition_apply]
  simp only [smul_apply,sum_apply]

  rw [div_eq_inv_mul]
  congr 1
  have h := Finset.sum_attach (C.offers e) (fun a => z (C.left e a) + z (C.right e a))
  change (∑ a ∈ (C.offers e).attach.map (C.attachAt e), (z (A.left a) + z (A.right a))) = _
  rw [Finset.sum_map]
  change (∑ a ∈ (C.offers e).attach, (z (C.left e a.1) + z (C.right e a.1))) = _
  rw [h]
  simp only [Finset.sum_apply,triangleBlock_coord]
  rw [← Finset.sum_filter]
  have hset : Finset.univ.filter (fun a : CutFace os => e ∈ physicalFace g os hw a) =
      C.offers e := by
    ext a
    simp [C,mem_physicalCatalog,mem_physicalFace]
  rw [hset]
  apply Finset.sum_congr rfl
  intro a ha
  have he : e ∈ physicalFace g os hw a :=
    (mem_physicalFace g os hw a e).mpr ((mem_physicalCatalog g os hw a e).mp ha)
  obtain ⟨hh,hne⟩ :=
    cutCatalog_children os.attach (physicalFace g os hw) (physicalFace_card g os hw) e a he
  change (physicalFace g os hw a).erase e = {C.left e a,C.right e a} at hh
  change C.left e a ≠ C.right e a at hne
  rw [hh,Finset.sum_insert (by simpa using hne),Finset.sum_singleton]


theorem triangleBlock_coeff (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (a : CutFace os) (z : CutEdge g → ℝ) (e : CutEdge g) :
    triangleBlock g os hw a z e =
      ∑ f, if e ∈ physicalFace g os hw a ∧ f ∈ physicalFace g os hw a ∧ f ≠ e then z f else 0 := by
  rw [triangleBlock_coord]
  rw [← Finset.sum_filter]
  by_cases he : e ∈ physicalFace g os hw a
  · rw [ite_eq_left he]
    congr 1
    ext f
    simp [he,Finset.mem_erase,and_comm]
  · rw [ite_eq_right he]
    simp [he]

theorem triangleBlock_symmetric (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (a : CutFace os) :
    cavitySymmetric (resourceOpEuclidean (triangleBlock g os hw a)) := by
  intro x y
  simp only [PiLp.inner_apply,RCLike.inner_apply,RCLike.conj_to_real,resourceOpEuclidean,
    AlgHom.coe_mk,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,
    ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    resourceEuclidean_coord,triangleBlock_coeff,resourceEuclidean_symm_coord]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  have heq :
      u ∈ physicalFace g os hw a ∧ v ∈ physicalFace g os hw a ∧ v ≠ u ↔
      v ∈ physicalFace g os hw a ∧ u ∈ physicalFace g os hw a ∧ u ≠ v := by
    exact ⟨fun h => ⟨h.2.1,h.1,Ne.symm h.2.2⟩, fun h => ⟨h.2.1,h.1,Ne.symm h.2.2⟩⟩
  simp only [heq]
  split <;> simp [mul_comm]

set_option maxHeartbeats 700000 in
theorem physicalTransition_symmetric (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (D : ℝ) :
    cavitySymmetric (resourceOpEuclidean (physicalTransition g os hw D)) := by
  let T (a : CutFace os) : EucOp (CutEdge g) :=
    resourceOpEuclidean (triangleBlock g os hw a)
  have hmap : resourceOpEuclidean (physicalTransition g os hw D) =
      D⁻¹ • ∑ a : CutFace os, T a := by
    dsimp only [T]
    rw [physicalTransition_by_triangles, map_smul, map_sum]
  intro x y
  have hsum : (∑ a : CutFace os, inner ℝ x (T a y)) =
      ∑ a : CutFace os, inner ℝ (T a x) y :=
    Finset.sum_congr rfl (fun a _ => triangleBlock_symmetric g os hw a x y)
  rw [hmap]
  simpa only [smul_apply,real_inner_smul_left,real_inner_smul_right,
    sum_apply,inner_sum,sum_inner]
    using congrArg (fun z : ℝ => D⁻¹ * z) hsum






theorem physical_link_symmetric (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (D : ℝ) (x : GraphVertex g) :
    cavitySymmetric (localLinkOp (physicalTransition g os hw D) (graphLeft g) (graphRight g) x) := by
  intro u v
  simp only [localLinkOp,ContinuousLinearMap.comp_apply]
  rw [starMask_inner, physicalTransition_symmetric g os hw D, starMask_inner]

end Physical

end JSP960.BookPrivateCavity


module

public import BookPrivateCavityPhysicalLinkTrace
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open MeasureTheory Set
open scoped BigOperators

noncomputable local instance : DecidableEq Offer := Classical.decEq _

theorem face_edge_endpoints_count (a : Offer) (u : ℕ)
    (hu : u ∈ faceVerts a) :
    (∑ e ∈ faceEdges a, if endpointOf e u then (1:ℝ) else 0) = 2 := by
  rcases a with ⟨a,b,c,hab,hbc⟩
  have hac := hab.trans hbc
  simp only [mem_faceVerts] at hu
  rcases hu with rfl | rfl | rfl
  all_goals norm_num [faceEdges,Offer.edges,endpointOf,ne_of_lt hab,ne_of_lt hbc,ne_of_lt hac,
    ne_of_gt hab,ne_of_gt hbc,ne_of_gt hac,Finset.filter_insert,Finset.filter_singleton]

theorem physical_face_star_count (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (a : CutFace os) (x : GraphVertex g)
    (e : CutEdge g) (he : e ∈ physicalFace g os hw a) (hx : endpointOf e.1 x.1) :
    ∑ f ∈ physicalFace g os hw a, starMark (graphLeft g) (graphRight g) x f = 2 := by
  have hverts := face_edge_endpoints ((mem_physicalFace g os hw a e).mp he)
  have hx' : x.1 ∈ faceVerts a.1 := by
    rcases hx with h | h
    · simpa only [h] using hverts.1
    · simpa only [h] using hverts.2
  rw [physicalFace, Finset.sum_map]
  simp_rw [graphStarMark]
  have h := Finset.sum_attach (faceEdges a.1) (fun i => if endpointOf i x.1 then (1:ℝ) else 0)
  change (∑ i ∈ (faceEdges a.1).attach, if endpointOf i.1 x.1 then (1:ℝ) else 0) = 2
  rw [h]
  exact face_edge_endpoints_count a.1 x.1 hx'

theorem physical_children_in_star_one (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (a : CutFace os) (x : GraphVertex g)
    (e : CutEdge g) (he : e ∈ physicalFace g os hw a) (hx : endpointOf e.1 x.1) :
    let C := physicalCatalog g os hw
    starMark (graphLeft g) (graphRight g) x (C.left e a) +
      starMark (graphLeft g) (graphRight g) x (C.right e a) = 1 := by
  let C := physicalCatalog g os hw
  obtain ⟨hpair,hne⟩ := cutCatalog_children os.attach (physicalFace g os hw)
    (physicalFace_card g os hw) e a he
  change (physicalFace g os hw a).erase e = {C.left e a,C.right e a} at hpair
  change C.left e a ≠ C.right e a at hne
  have h := Finset.sum_erase_add (physicalFace g os hw a)
    (fun f => starMark (graphLeft g) (graphRight g) x f) he

  rw [physical_face_star_count g os hw a x e he hx,graphStarMark,ite_eq_left hx,
    hpair,Finset.sum_insert (by simpa using hne),Finset.sum_singleton] at h
  linarith only [h]


theorem physicalLink_starUnit_coord (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (D : ℝ) (x : GraphVertex g) (e : CutEdge g) :
    let C := physicalCatalog g os hw
    let A := localLinkOp (physicalTransition g os hw D) (graphLeft g) (graphRight g) x
    let u := starUnitVector (graphLeft g) (graphRight g) x
    A u e = u e * ((C.offers e).card : ℝ) / D := by
  let C := physicalCatalog g os hw
  let J := C.toPrivateIncidence (cutCatalog_incidence _ _ _)
  let l := graphLeft g
  let r := graphRight g
  let u := starUnitVector l r x
  let b := (Real.sqrt (incidenceDegree l r x))⁻¹
  let m (f : CutEdge g) := starMark l r x f
  change (localLinkOp (physicalTransition g os hw D) l r x) u e = _
  simp only [localLinkOp, ContinuousLinearMap.comp_apply, resourceOpEuclidean,
    AlgHom.coe_mk,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,ContinuousLinearEquiv.coe_coe,
    starMask_coord,resourceEuclidean_coord]
  change m e * (J.transition D (fun f => m f * u f) e) = _
  rw [J.transition_apply]
  have hmark (j : CutEdge g) : m j ^ 2 = m j := starMark_sq l r x j
  have hmul (j : CutEdge g) : m j * u j = b * m j := by
    change m j * (b * m j) = b * m j
    rw [show m j * (b * m j) = b * m j ^ 2 by ring,hmark]
  change m e * ((∑ a ∈ J.faces e, (m (J.left a) * u (J.left a) +
    m (J.right a) * u (J.right a)))/D) = b * m e * ((C.offers e).card : ℝ) / D
  simp_rw [hmul]
  by_cases hx : endpointOf e.1 x.1
  · have hm : m e = 1 := by dsimp [m,l,r]; rw [graphStarMark,ite_eq_left hx]
    rw [hm,one_mul,mul_one]
    have hf (a : C.Mark) (ha : a ∈ J.faces e) :
        b * m (J.left a) + b * m (J.right a) = b := by
      change a ∈ (C.offers e).attach.map (C.attachAt e) at ha
      obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp ha
      have he := (mem_physicalFace g os hw p.1 e).mpr
        ((mem_physicalCatalog g os hw p.1 e).mp p.2)
      rw [← mul_add]
      change b * (m (C.left e p.1) + m (C.right e p.1)) = b
      rw [physical_children_in_star_one g os hw p.1 x e he hx, mul_one]
    rw [Finset.sum_congr rfl hf]
    have hcard : (J.faces e).card = (C.offers e).card :=
      toPrivateIncidence_card C (cutCatalog_incidence _ _ _) e
    rw [Finset.sum_const,nsmul_eq_mul,hcard,mul_comm]
  · have hm : m e = 0 := by dsimp [m,l,r]; rw [graphStarMark,ite_eq_right hx]
    simp [hm]

theorem physicalLink_starUnit_drift (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (D : ℝ) (x : GraphVertex g)
    (hno : ∀ e : CutEdge g, e.1.1 ≠ e.1.2)
    {η : ℝ} (hη : 0 ≤ η)
    (hCount : ∀ e, |1-(((physicalCatalog g os hw).offers e).card : ℝ)/D| ≤ η) :
    let A := localLinkOp (physicalTransition g os hw D) (graphLeft g) (graphRight g) x
    let u := starUnitVector (graphLeft g) (graphRight g) x
    ‖A u-u‖ ≤ η := by
  let A := localLinkOp (physicalTransition g os hw D) (graphLeft g) (graphRight g) x
  let u := starUnitVector (graphLeft g) (graphRight g) x
  change ‖A u-u‖ ≤ η
  have hu : ‖u‖ = 1 := starUnitVector_norm _ _ _
    (fun e h => hno e (congrArg Subtype.val h)) (graphDegree_pos g x)
  have hs : ‖A u-u‖^2 ≤ η^2 := by
    rw [← mul_one (η^2), ← show ‖u‖^2 = 1 by rw [hu]; norm_num]
    rw [euclidean_norm_sq (A u-u),euclidean_norm_sq u,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    simp only [PiLp.sub_apply]
    rw [physicalLink_starUnit_coord]
    have hShape : u e * (((physicalCatalog g os hw).offers e).card : ℝ) / D - u e =
        u e * ((((physicalCatalog g os hw).offers e).card : ℝ) / D - 1) := by ring
    rw [hShape,mul_pow,mul_comm (η^2)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [abs_sub_comm]
    exact hCount e
  nlinarith [norm_nonneg (A u-u)]


section Schur
variable {R : Type*} [Fintype R] [DecidableEq R]

theorem euclidean_coordinate_expansion (f : EuclideanSpace ℝ R) :
    f = ∑ i, f i • EuclideanSpace.single i 1 := by
  ext j
  change _ = PiLp.proj (𝕜 := ℝ) 2 (fun _ : R => ℝ) j (∑ i, f i • EuclideanSpace.single i 1)
  rw [map_sum]
  change f j = ∑ i, (f i • EuclideanSpace.single i (1:ℝ)) j
  simp only [PiLp.smul_apply,smul_eq_mul,PiLp.single_apply,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; rw [ite_eq_right (Ne.symm hb)]
  · simp

theorem eucOperator_expand (A : EucOp R) (f : EuclideanSpace ℝ R) (i : R) :
    A f i = ∑ j, (A (EuclideanSpace.single j 1)) i * f j := by
  conv_lhs => rw [euclidean_coordinate_expansion f]
  rw [map_sum]
  change PiLp.proj (𝕜 := ℝ) 2 (fun _ : R => ℝ) i (∑ j, A (f j • EuclideanSpace.single j 1)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  change f j * A (EuclideanSpace.single j 1) i = _
  ring

theorem symmetric_nonnegative_row_bound (A : EucOp R) (hSym : cavitySymmetric A) {H : ℝ}
    (hH : 0 ≤ H) (hPos : ∀ i j, 0 ≤ A (EuclideanSpace.single j 1) i)
    (hrow : ∀ i, ∑ j, A (EuclideanSpace.single j 1) i ≤ H) : ‖A‖ ≤ H := by
  let W (i j : R) := A (EuclideanSpace.single j 1) i
  have hsym (i j : R) : W i j = W j i := by
    have h := hSym (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simpa [W,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right] using h
  apply ContinuousLinearMap.opNorm_le_bound _ hH
  intro f
  have hb (i : R) : (A f i)^2 ≤ H * ∑ j, W i j * (f j)^2 := by
    rw [eucOperator_expand]
    change (∑ j, W i j * f j)^2 ≤ _
    let w (j : R) := Real.sqrt (W i j)
    have hw (j : R) : (w j)^2 = W i j := Real.sq_sqrt (hPos i j)
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun j => w j * f j)
    have hExpand : (∑ j, w j * (w j * f j)) = ∑ j, W i j * f j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc,← pow_two,hw]
    simp_rw [hExpand, mul_pow,hw] at hc
    have hn : 0 ≤ ∑ j, W i j * (f j)^2 :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (hPos i j) (sq_nonneg _))
    exact hc.trans (mul_le_mul_of_nonneg_right (hrow i) hn)
  have hSq : ‖A f‖^2 ≤ H^2*‖f‖^2 := by
    rw [euclidean_norm_sq (A f),euclidean_norm_sq f]
    calc
      _ ≤ ∑ i, H * ∑ j, W i j * (f j)^2 := Finset.sum_le_sum (fun i _ => hb i)
      _ = H * ∑ j, (∑ i, W i j) * (f j)^2 := by
        rw [← Finset.mul_sum,Finset.sum_comm]
        simp_rw [Finset.sum_mul]
      _ ≤ H * ∑ j, H * (f j)^2 := by
        apply mul_le_mul_of_nonneg_left _ hH
        apply Finset.sum_le_sum
        intro j _
        simp_rw [hsym _ j]
        exact mul_le_mul_of_nonneg_right (hrow j) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, ← mul_assoc, pow_two]
  rw [← mul_pow] at hSq
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hH (norm_nonneg _)) hSq

end Schur


theorem physicalLink_nonneg (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) {D : ℝ} (hD : 0 < D) (x : GraphVertex g)
    (f : EuclideanSpace ℝ (CutEdge g)) (hf : ∀ e, 0 ≤ f e) (e : CutEdge g) :
    0 ≤ localLinkOp (physicalTransition g os hw D) (graphLeft g) (graphRight g) x f e := by
  let C := physicalCatalog g os hw
  let J := C.toPrivateIncidence (cutCatalog_incidence _ _ _)
  let m (e : CutEdge g) := starMark (graphLeft g) (graphRight g) x e
  have hm (i : CutEdge g) : 0 ≤ m i := by unfold m starMark; split <;> norm_num
  change 0 ≤ m e * J.transition D (fun i => m i * f i) e
  rw [J.transition_apply]
  exact mul_nonneg (hm _) (div_nonneg (Finset.sum_nonneg (fun a _ =>
    add_nonneg (mul_nonneg (hm _) (hf _)) (mul_nonneg (hm _) (hf _)))) hD.le)

theorem physicalLink_row_bound (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) {D H : ℝ} (hD : 0 < D) (hH : 0 ≤ H) (x : GraphVertex g)
    (hCount : ∀ e, (((physicalCatalog g os hw).offers e).card : ℝ)/D ≤ H) :
    ‖localLinkOp (physicalTransition g os hw D) (graphLeft g) (graphRight g) x‖ ≤ H := by
  let A := localLinkOp (physicalTransition g os hw D) (graphLeft g) (graphRight g) x
  let u := starUnitVector (graphLeft g) (graphRight g) x
  let b := (Real.sqrt (incidenceDegree (graphLeft g) (graphRight g) x))⁻¹
  let m (e : CutEdge g) := starMark (graphLeft g) (graphRight g) x e
  let one : EuclideanSpace ℝ (CutEdge g) := resourceEuclidean (fun _ => 1)
  have hb : 0 < b := inv_pos.mpr (Real.sqrt_pos.mpr (graphDegree_pos g x))
  have hmask : starMask (graphLeft g) (graphRight g) x u =
      b • starMask (graphLeft g) (graphRight g) x one := by
    ext e
    change m e * (b * m e) = b * (m e * 1)
    rw [show m e * (b * m e) = b * (m e)^2 by ring, starMark_sq, mul_one]
  have hu : A u = b • A one := by
    simp only [A,localLinkOp, ContinuousLinearMap.comp_apply,hmask,map_smul]
  have hh (i : CutEdge g) :
      A one i = m i * (((physicalCatalog g os hw).offers i).card : ℝ) / D := by
    have h := physicalLink_starUnit_coord g os hw D x i
    change A u i = (b*m i)*(((physicalCatalog g os hw).offers i).card : ℝ)/D at h
    rw [hu, PiLp.smul_apply, smul_eq_mul] at h
    apply (mul_right_inj' hb.ne').mp
    rw [h]
    ring
  apply symmetric_nonnegative_row_bound A (physical_link_symmetric g os hw D x) hH
  · intro i j
    exact physicalLink_nonneg g os hw hD x _ (fun e => by
      rw [PiLp.single_apply]; split <;> norm_num) i
  · intro i
    have h := eucOperator_expand A one i
    change A one i = ∑ j, (A (EuclideanSpace.single j 1)) i * 1 at h
    simp only [mul_one] at h
    rw [← h,hh]
    by_cases hx : endpointOf i.1 x.1
    · have hm : m i = 1 := by dsimp [m]; rw [graphStarMark,ite_eq_left hx]
      simpa [hm] using hCount i
    · have hm : m i = 0 := by dsimp [m]; rw [graphStarMark,ite_eq_right hx]
      simpa [hm] using hH


noncomputable def physicalLocalTrace (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (D : ℝ) (x : GraphVertex g) (m : ℕ) : ℝ :=
  cavityTrace ((localLinkOp (physicalTransition g os hw D) (graphLeft g) (graphRight g) x)^m)

theorem physical_link_discrepancy_of_trace (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) {D η β : ℝ} (hD : 0 < D) (hη : 0 ≤ η)
    (hβ : 0 ≤ β) (hno : ∀ e : CutEdge g, e.1.1 ≠ e.1.2)
    (hCount : ∀ e, |1-(((physicalCatalog g os hw).offers e).card : ℝ)/D| ≤ η)
    (x : GraphVertex g) (j : ℕ)
    (htrace : physicalLocalTrace g os hw D x (2^(j+1)) ≤
      (max 0 (1-η*(∑ i ∈ Finset.range (2^j),(1+η)^i)))^2 + β^(2^(j+1))) :
    ‖localLinkDiscrepancy (physicalTransition g os hw D) (graphLeft g) (graphRight g) x‖ ≤ η+β := by
  have hH : 0 ≤ 1+η := by linarith
  apply local_link_of_trace _ _ _ x (fun e h => hno e (congrArg Subtype.val h))
    (graphDegree_pos g x) (physical_link_symmetric g os hw D x) j hH hη hβ _ _ htrace
  · apply physicalLink_row_bound g os hw hD hH x
    intro e
    linarith [(abs_le.mp (hCount e)).1]
  · exact physicalLink_starUnit_drift g os hw D x hno hη hCount

end JSP960.BookPrivateCavity


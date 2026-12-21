module

public import BookPrivateCavitySpectralBook
@[expose] public section

namespace JSP960.BookPrivateCavity
open scoped BigOperators

variable {X F : Type*} [Fintype X] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Bilinear overlap bound: every coordinate can contribute to at most
two of the stars. No sign assumption on the individual link errors. -/
theorem two_star_operator_norm (P : X → F →L[ℝ] F) (T : X → F →L[ℝ] F)
    (hcount : ∀ v : F, (∑ i, ‖P i v‖^2) ≤ 2*‖v‖^2)
    {δ : ℝ} (hδ : 0 ≤ δ) (hT : ∀ i, ‖T i‖ ≤ δ)
    (hsupp : ∀ i x y, (inner ℝ x (T i y) : ℝ) = inner ℝ (P i x) (T i (P i y))) :
    ‖(∑ i, T i)‖ ≤ 2*δ := by
  let S : F →L[ℝ] F := ∑ i, T i
  have hpair (x y : F) : (inner ℝ x (S y) : ℝ) ≤ 2*δ*‖x‖*‖y‖ := by
    unfold S
    rw [sum_apply,inner_sum]
    rw [Finset.sum_congr rfl (fun i _ => hsupp i x y)]
    have hb (i : X) : (inner ℝ (P i x) (T i (P i y)) : ℝ) ≤ δ*(‖P i x‖*‖P i y‖) := by
      calc
        _ ≤ ‖inner ℝ (P i x) (T i (P i y))‖ := Real.le_norm_self _
        _ ≤ ‖P i x‖ * ‖T i (P i y)‖ := norm_inner_le_norm _ _
        _ ≤ ‖P i x‖ * (δ * ‖P i y‖) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact ((T i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hT i) (norm_nonneg _))
        _ = _ := by ring
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => ‖P i x‖) (fun i => ‖P i y‖)
    have hh : (∑ i, ‖P i x‖*‖P i y‖) ≤ 2*‖x‖*‖y‖ := by
      have hmul : (∑ i, ‖P i x‖^2) * (∑ i, ‖P i y‖^2) ≤
          (2*‖x‖^2)*(2*‖y‖^2) :=
        mul_le_mul (hcount x) (hcount y) (by positivity) (by positivity)
      have hbound := hCS.trans hmul
      have hpos : 0 ≤ ∑ i, ‖P i x‖*‖P i y‖ := by positivity
      have hpos' : 0 ≤ 2*‖x‖*‖y‖ := by positivity
      nlinarith
    calc
      _ ≤ ∑ i, δ*(‖P i x‖*‖P i y‖) := Finset.sum_le_sum (fun i _ => hb i)
      _ = δ*(∑ i, ‖P i x‖*‖P i y‖) := by rw [Finset.mul_sum]
      _ ≤ δ*(2*‖x‖*‖y‖) := mul_le_mul_of_nonneg_left hh hδ
      _ = _ := by ring
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  have h := hpair (S y) y
  rw [real_inner_self_eq_norm_sq] at h
  by_cases hy : ‖S y‖ = 0
  · change ‖S y‖ ≤ _
    rw [hy]
    positivity
  · have hy' : 0 < ‖S y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)
    change ‖S y‖ ≤ _
    exact le_of_mul_le_mul_right (by nlinarith : ‖S y‖ * ‖S y‖ ≤ (2*δ*‖y‖) * ‖S y‖) hy'


section Masks
variable {R Y : Type*} [Fintype R] [Fintype Y] [DecidableEq Y]

noncomputable def starMark (l r : R → Y) (x : Y) (e : R) : ℝ :=
  if l e = x ∨ r e = x then 1 else 0

noncomputable def starMask (l r : R → Y) (x : Y) :
    EuclideanSpace ℝ R →L[ℝ] EuclideanSpace ℝ R :=
  resourceOpEuclidean (ContinuousLinearMap.pi (fun e => starMark l r x e • projReal e))

omit [Fintype Y] in
@[simp] theorem starMask_coord (l r : R → Y) (x : Y) (f : EuclideanSpace ℝ R) (e : R) :
    starMask l r x f e = starMark l r x e * f e := rfl

omit [Fintype R] [Fintype Y] in
theorem starMark_sq_le (l r : R → Y) (x : Y) (e : R) :
    starMark l r x e ^ 2 ≤ lhit l x e + lhit r x e := by
  by_cases h : l e = x <;> by_cases h' : r e = x <;> norm_num [starMark,lhit,h,h']

theorem two_star_masks (l r : R → Y) (f : EuclideanSpace ℝ R) :
    (∑ x, ‖starMask l r x f‖^2) ≤ 2*‖f‖^2 := by
  have hf (z : EuclideanSpace ℝ R) : ‖z‖^2 = ∑ e, (z e)^2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg ‖z i‖))]
    simp only [Real.norm_eq_abs, sq_abs]
  simp_rw [hf,starMask_coord,mul_pow]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ ∑ x, (lhit l x e + lhit r x e) := Finset.sum_le_sum (fun x _ => starMark_sq_le l r x e)
    _ = 2 := by
      simp only [Finset.sum_add_distrib, lhit]
      norm_num

omit [Fintype Y] in
theorem starMask_inner (l r : R → Y) (x : Y) (a b : EuclideanSpace ℝ R) :
    (inner ℝ a (starMask l r x b) : ℝ) = inner ℝ (starMask l r x a) b := by
  simp only [PiLp.inner_apply,starMask_coord,RCLike.inner_apply,RCLike.conj_to_real]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [Fintype Y] in
theorem starMask_idem (l r : R → Y) (x : Y) (a : EuclideanSpace ℝ R) :
    starMask l r x (starMask l r x a) = starMask l r x a := by
  ext e
  simp only [starMask_coord]
  unfold starMark
  split <;> simp

theorem two_star_masks_operator (l r : R → Y)
    (T : Y → EuclideanSpace ℝ R →L[ℝ] EuclideanSpace ℝ R)
    {δ : ℝ} (hδ : 0 ≤ δ) (hT : ∀ x, ‖T x‖ ≤ δ)
    (hsupp : ∀ x, T x = (starMask l r x).comp ((T x).comp (starMask l r x))) :
    ‖(∑ x, T x)‖ ≤ 2*δ := by
  apply two_star_operator_norm (starMask l r) T (two_star_masks l r) hδ hT
  intro x a b
  conv_lhs => rw [hsupp x]
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply, starMask_inner]


noncomputable def maxStarMask (l r : R → Y) (x : Y) : (R → ℝ) →L[ℝ] (R → ℝ) :=
  ContinuousLinearMap.pi (fun e => starMark l r x e • projReal e)

omit [Fintype Y] in
@[simp] theorem maxStarMask_coord (l r : R → Y) (x : Y) (f : R → ℝ) (e : R) :
    maxStarMask l r x f e = starMark l r x e * f e := rfl

noncomputable def maxStarMean (l r : R → Y) (x : Y) : (R → ℝ) →L[ℝ] (R → ℝ) :=
  ContinuousLinearMap.pi (fun e => (starMark l r x e) • ((incidenceDegree l r x)⁻¹ •
    ∑ f, (starMark l r x f) • projReal f))

omit [Fintype Y] in
theorem maxStarMean_coord (l r : R → Y) (x : Y) (f : R → ℝ) (e : R) :
    maxStarMean l r x f e = starMark l r x e *
      ((incidenceDegree l r x)⁻¹ * ∑ j, (starMark l r x j) * f j) := by
  simp [maxStarMean, sum_apply, smul_eq_mul]

omit [Fintype R] [Fintype Y] in
theorem starMark_eq_add (l r : R → Y) (hno : ∀ e, l e ≠ r e) (e : R) (x : Y) :
    starMark l r x e = lhit l x e + lhit r x e := by
  by_cases h : l e = x <;> by_cases h' : r e = x <;> simp [starMark,lhit,h,h']
  exact (hno e (h.trans h'.symm)).elim

theorem starMean_decompose (l r : R → Y) (hno : ∀ e, l e ≠ r e) :
    (∑ x, maxStarMean l r x) = (incidenceU l r).comp (incidenceV l r) := by
  ext f e
  simp only [sum_apply, Finset.sum_apply, maxStarMean_coord,
    ContinuousLinearMap.comp_apply, incidenceU_apply]
  simp_rw [starMark_eq_add l r hno, ← incidenceV_apply]
  simp only [add_mul,Finset.sum_add_distrib,lhit,ite_mul,one_mul,zero_mul]
  simp

omit [Fintype Y] in
theorem starMask_mean_support (l r : R → Y) (x : Y) :
    resourceOpEuclidean (maxStarMean l r x) = (starMask l r x).comp
      ((resourceOpEuclidean (maxStarMean l r x)).comp (starMask l r x)) := by
  ext f e
  simp only [resourceOpEuclidean, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    resourceEuclidean_coord, maxStarMean_coord, resourceEuclidean_symm_coord,starMask_coord]
  have hmark (j : R) : starMark l r x j * starMark l r x j = starMark l r x j := by
    unfold starMark
    split <;> norm_num
  simp_rw [← mul_assoc (starMark l r x _) (starMark l r x _), hmark]



noncomputable def localLinkDiscrepancy (C : (R → ℝ) →L[ℝ] (R → ℝ))
    (l r : R → Y) (x : Y) : EuclideanSpace ℝ R →L[ℝ] EuclideanSpace ℝ R :=
  (starMask l r x).comp ((resourceOpEuclidean C).comp (starMask l r x)) -
    resourceOpEuclidean (maxStarMean l r x)

omit [Fintype Y] in
theorem localLinkDiscrepancy_support (C : (R → ℝ) →L[ℝ] (R → ℝ)) (l r : R → Y) (x : Y) :
    localLinkDiscrepancy C l r x = (starMask l r x).comp
      ((localLinkDiscrepancy C l r x).comp (starMask l r x)) := by
  ext f e
  simp only [localLinkDiscrepancy,ContinuousLinearMap.comp_apply,
    sub_apply,ContinuousLinearMap.map_sub,starMask_idem]
  have h := congrArg (fun T : EuclideanSpace ℝ R →L[ℝ] EuclideanSpace ℝ R => T f e)
    (starMask_mean_support l r x)
  simp only [ContinuousLinearMap.comp_apply] at h
  simp only [PiLp.sub_apply]
  rw [← h]

theorem localLinkDiscrepancy_to_resource (C : (R → ℝ) →L[ℝ] (R → ℝ))
    (l r : R → Y) (hno : ∀ e, l e ≠ r e)
    (hdecomp : (∑ x, (maxStarMask l r x).comp (C.comp (maxStarMask l r x))) = C)
    {δ : ℝ} (hδ : 0 ≤ δ) (hLoc : ∀ x, ‖localLinkDiscrepancy C l r x‖ ≤ δ) :
    ‖resourceOpEuclidean C -
      resourceOpEuclidean ((incidenceU l r).comp (incidenceV l r))‖ ≤ 2*δ := by
  have hp : (∑ x, localLinkDiscrepancy C l r x) =
      resourceOpEuclidean C - resourceOpEuclidean ((incidenceU l r).comp (incidenceV l r)) := by
    simp only [localLinkDiscrepancy,Finset.sum_sub_distrib]
    conv_rhs => rw [← hdecomp,← starMean_decompose l r hno]
    simp only [map_sum]
    rfl
  rw [← hp]
  exact two_star_masks_operator l r _ hδ hLoc (localLinkDiscrepancy_support C l r)


open JSP960.BookJointSurvival

theorem transition_star_decompose {T I : Type*} [Fintype I] (C : PrivateIncidence R T I)
    (l r : R → Y) (D : ℝ)
    (hL : ∀ e a, a ∈ C.faces e → ∑ x, starMark l r x e * starMark l r x (C.left a) = 1)
    (hR : ∀ e a, a ∈ C.faces e → ∑ x, starMark l r x e * starMark l r x (C.right a) = 1) :
    (∑ x, (maxStarMask l r x).comp ((C.transition D).comp (maxStarMask l r x))) =
      C.transition D := by
  ext f e
  simp only [sum_apply,Finset.sum_apply,ContinuousLinearMap.comp_apply,
    maxStarMask_coord,C.transition_apply]
  simp only [div_eq_mul_inv, ← mul_assoc,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  calc
    _ = ∑ x, ((starMark l r x e * starMark l r x (C.left a)) * f (C.left a) +
        (starMark l r x e * starMark l r x (C.right a)) * f (C.right a)) * D⁻¹ := by
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        hL e a ha,hR e a ha,one_mul,one_mul]

end Masks


section Physical

open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
noncomputable local instance : DecidableEq Offer := Classical.decEq _

def endpointOf (e : Edge) (v : ℕ) : Prop := e.1 = v ∨ e.2 = v
instance (e : Edge) (v : ℕ) : Decidable (endpointOf e v) :=
  inferInstanceAs (Decidable (_ = _ ∨ _ = _))

theorem face_edges_share_unique (a : Offer) {e f : Edge}
    (he : e ∈ faceEdges a) (hf : f ∈ faceEdges a) (hne : e ≠ f) :
    ∃! v, endpointOf e v ∧ endpointOf f v := by
  rcases a with ⟨a,b,c,hab,hbc⟩
  have hac := hab.trans hbc
  simp only [mem_faceEdges, Offer.edges, List.mem_cons,List.not_mem_nil,or_false] at he hf
  rcases he with rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl
  all_goals try exact (hne rfl).elim
  all_goals simp only [endpointOf]
  · refine ⟨b,⟨Or.inr rfl,Or.inl rfl⟩,?_⟩
    intro y h
    omega
  · refine ⟨a,⟨Or.inl rfl,Or.inl rfl⟩,?_⟩
    intro y h
    omega
  · refine ⟨b,⟨Or.inl rfl,Or.inr rfl⟩,?_⟩
    intro y h
    omega
  · refine ⟨c,⟨Or.inr rfl,Or.inr rfl⟩,?_⟩
    intro y h
    omega
  · refine ⟨a,⟨Or.inl rfl,Or.inl rfl⟩,?_⟩
    intro y h
    omega
  · refine ⟨c,⟨Or.inr rfl,Or.inr rfl⟩,?_⟩
    intro y h
    omega

theorem graphStarMark (g : Graph) (e : CutEdge g) (x : GraphVertex g) :
    starMark (graphLeft g) (graphRight g) x e = if endpointOf e.1 x.1 then 1 else 0 := by
  have h : (graphLeft g e = x ∨ graphRight g e = x) ↔ endpointOf e.1 x.1 := by
    unfold endpointOf
    exact or_congr Subtype.ext_iff Subtype.ext_iff
  unfold starMark
  by_cases hx : endpointOf e.1 x.1
  · rw [ite_eq_left (h.mpr hx), ite_eq_left hx]
  · rw [ite_eq_right (fun hy => hx (h.mp hy)), ite_eq_right hx]

theorem physical_star_share_one (g : Graph) (a : Offer) (e f : CutEdge g)
    (he : e.1 ∈ faceEdges a) (hf : f.1 ∈ faceEdges a) (hne : e ≠ f) :
    ∑ x : GraphVertex g,
      starMark (graphLeft g) (graphRight g) x e *
        starMark (graphLeft g) (graphRight g) x f = 1 := by
  classical
  obtain ⟨u,hu,hUnique⟩ := face_edges_share_unique a he hf (fun h => hne (Subtype.ext h))
  have hm : u ∈ graphEndpoints g := by
    rcases hu.1 with h | h
    · rw [← h]
      exact (graphLeft g e).2
    · rw [← h]
      exact (graphRight g e).2
  let v : GraphVertex g := ⟨u,hm⟩
  rw [Finset.sum_eq_single v]
  · rw [graphStarMark, graphStarMark,ite_eq_left hu.1,ite_eq_left hu.2,one_mul]
  · intro x _ hx
    rw [graphStarMark, graphStarMark]
    by_cases he' : endpointOf e.1 x.1
    · rw [ite_eq_left he',one_mul,ite_eq_right (fun hf' => hx (Subtype.ext (hUnique _ ⟨he',hf'⟩)))]
    · rw [ite_eq_right he',zero_mul]
  · simp


noncomputable def physicalTransition (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (D : ℝ) : (CutEdge g → ℝ) →L[ℝ] (CutEdge g → ℝ) :=
  ((physicalCatalog g os hw).toPrivateIncidence (cutCatalog_incidence _ _ _)).transition D


theorem physical_offer_children_share (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (e : CutEdge g) (a : CutFace os)
    (ha : a ∈ (physicalCatalog g os hw).offers e) :
    let C := physicalCatalog g os hw
    (∑ x : GraphVertex g, starMark (graphLeft g) (graphRight g) x e *
      starMark (graphLeft g) (graphRight g) x (C.left e a)) = 1 ∧
    (∑ x : GraphVertex g, starMark (graphLeft g) (graphRight g) x e *
      starMark (graphLeft g) (graphRight g) x (C.right e a)) = 1 := by
  let C := physicalCatalog g os hw
  have hh : e.1 ∈ faceEdges a.1 := (mem_physicalCatalog g os hw a e).mp ha
  have he := (mem_physicalFace g os hw a e).mpr hh
  have hpair : (physicalFace g os hw a).erase e = {C.left e a, C.right e a} :=
    (cutCatalog_children os.attach (physicalFace g os hw) (physicalFace_card g os hw) e a he).1
  have hl : C.left e a ∈ (physicalFace g os hw a).erase e := by
    rw [hpair]
    exact Finset.mem_insert_self _ _
  have hr : C.right e a ∈ (physicalFace g os hw a).erase e := by
    rw [hpair]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact ⟨physical_star_share_one g a.1 e (C.left e a) hh
      ((mem_physicalFace g os hw a _).mp (Finset.mem_of_mem_erase hl))
      (Finset.ne_of_mem_erase hl).symm,
    physical_star_share_one g a.1 e (C.right e a) hh
      ((mem_physicalFace g os hw a _).mp (Finset.mem_of_mem_erase hr))
      (Finset.ne_of_mem_erase hr).symm⟩

theorem physicalTransition_star_decompose (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (D : ℝ) :
    (∑ x : GraphVertex g, (maxStarMask (graphLeft g) (graphRight g) x).comp
      ((physicalTransition g os hw D).comp (maxStarMask (graphLeft g) (graphRight g) x))) =
      physicalTransition g os hw D := by
  let C := physicalCatalog g os hw
  let A := C.toPrivateIncidence (cutCatalog_incidence _ _ _)
  change (∑ x : GraphVertex g, (maxStarMask (graphLeft g) (graphRight g) x).comp
    ((A.transition D).comp (maxStarMask (graphLeft g) (graphRight g) x))) = A.transition D
  apply transition_star_decompose A (graphLeft g) (graphRight g) D
  · intro e v hv
    change v ∈ (C.offers e).attach.map (C.attachAt e) at hv
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hv
    exact (physical_offer_children_share g os hw e a.1 a.2).1
  · intro e v hv
    change v ∈ (C.offers e).attach.map (C.attachAt e) at hv
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hv
    exact (physical_offer_children_share g os hw e a.1 a.2).2

theorem physical_local_link_to_resource (g : Graph) (os : Finset Offer)
    (hw : ∀ a ∈ os, Eligible g a) (D : ℝ)
    (hno : ∀ e : CutEdge g, e.1.1 ≠ e.1.2)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hLoc : ∀ x : GraphVertex g,
      ‖localLinkDiscrepancy (physicalTransition g os hw D) (graphLeft g) (graphRight g) x‖ ≤ δ) :
    ‖resourceOpEuclidean (physicalTransition g os hw D) -
      resourceOpEuclidean ((incidenceU (graphLeft g) (graphRight g)).comp
        (incidenceV (graphLeft g) (graphRight g)))‖ ≤ 2*δ := by
  apply localLinkDiscrepancy_to_resource _ _ _ _ (physicalTransition_star_decompose g os hw D) hδ hLoc
  exact fun e h => hno e (congrArg Subtype.val h)

open MeasureTheory
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Eager JSP960.BookSingleSurvival.Replay
open scoped ENNReal

variable {Root : Type*} [Fintype Root] [DecidableEq Root] {g : Graph} {os : List Offer} {L : ℕ}

theorem canonical_private_book_with_local_links
    (hw : ∀ a ∈ os.toFinset, Eligible g a) (edgeWitness : CutEdge g) (tags : List Root)
    (e : Root → CutEdge g) (m : ℕ) (hn : 2*m = 0 ∨ 2*m - 1 ≤ L)
    {D r δ B η : ℝ} (k : ℕ) (hD : 0 < D) (hr0 : 0 < r) (hr : r ≤ 1/4)
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hno : ∀ e : CutEdge g, e.1.1 ≠ e.1.2)
    (hLoc : ∀ x : GraphVertex g,
      ‖localLinkDiscrepancy (physicalTransition g os.toFinset hw D)
        (graphLeft g) (graphRight g) x‖ ≤ η)
    (hCount : ∀ e, (((physicalCatalog g os.toFinset hw).offers e).card : ℝ)/D ≤ B)
    (hForce : ∀ e, |1 - (((physicalCatalog g os.toFinset hw).offers e).card : ℝ)/D| ≤ δ)
    (hmin : ∀ e, 2 ≤ ((physicalCatalog g os.toFinset hw).offers e).card)
    (hSmall : spectralBudget (CutEdge g) (normalizedFinalTime D) B (2*η) k * normalizedFinalTime D *
        (δ + B * (3 * (8 * normalizedFinalTime D / D) + 400 * r^2)) +
        8 * normalizedFinalTime D / D < r)

    (hm : 2 * (2 * (B * D))^2 ≤ (m : ℝ) + 1)
    {ε : ℝ}
    (hε : 2 * r * benchmark D 1 + (B * D) *
      (1/2 : ℝ)^m ≤ ε * benchmark D 1)
    (hε1 : ε ≤ 1) :
    let J := tags.toFinset
    let mass := ((Measure.pi (fun _ : Address Root g os L => clockMeasure))
      {get | ((book (fun o => catalog (nextCall o)) (2*m)
        (rootInput tags (fun tag => {e tag}) (1:ℝ))).run get).2 = true}).toReal
    (1 - ε)^J.card ≤ mass / benchmark D 1 ^ J.card ∧
      mass / benchmark D 1 ^ J.card ≤ (1 + ε)^J.card := by
  apply canonical_private_book_with_good_link hw edgeWitness tags e m hn k hD hr0 hr hδ hB
    (by positivity : 0 ≤ 2*η) _ hCount hForce hmin hSmall hm hε hε1
  exact physical_local_link_to_resource g os.toFinset hw D hno hη hLoc

end Physical

end JSP960.BookPrivateCavity

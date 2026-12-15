import BookPrivateCavityResourceSemigroup

namespace JSP960.BookPrivateCavity
open NormedSpace Set
open scoped BigOperators

variable {R X : Type*} [Fintype R] [Fintype X] [DecidableEq X]

abbrev projReal {I : Type*} [Fintype I] (i : I) : (I → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i

noncomputable def lhit (l : R → X) (x : X) (e : R) : ℝ := if l e = x then 1 else 0

noncomputable def incidenceDegree (l r : R → X) (x : X) : ℝ :=
  ∑ e, (lhit l x e + lhit r x e)

noncomputable def incidenceU (l r : R → X) : (X → ℝ) →L[ℝ] (R → ℝ) :=
  ContinuousLinearMap.pi (fun e => projReal (l e) + projReal (r e))

noncomputable def incidenceV (l r : R → X) : (R → ℝ) →L[ℝ] (X → ℝ) :=
  ContinuousLinearMap.pi (fun x => (incidenceDegree l r x)⁻¹ •
    ∑ e, (lhit l x e + lhit r x e) • projReal e)

noncomputable def incidenceW (l r : R → X) : (X → ℝ) →L[ℝ] (X → ℝ) :=
  ContinuousLinearMap.pi (fun x => (incidenceDegree l r x)⁻¹ •
    ∑ e, (lhit l x e • projReal (r e) + lhit r x e • projReal (l e)))

omit [Fintype R] [DecidableEq X] in
@[simp] theorem incidenceU_apply (l r : R → X) (f : X → ℝ) (e : R) :
    incidenceU l r f e = f (l e) + f (r e) := rfl

omit [Fintype X] in
@[simp] theorem incidenceV_apply (l r : R → X) (f : R → ℝ) (x : X) :
    incidenceV l r f x = (incidenceDegree l r x)⁻¹ *
      ∑ e, (lhit l x e + lhit r x e) * f e := by
  simp [incidenceV,ContinuousLinearMap.sum_apply,smul_eq_mul]

@[simp] theorem incidenceW_apply (l r : R → X) (f : X → ℝ) (x : X) :
    incidenceW l r f x = (incidenceDegree l r x)⁻¹ *
      ∑ e, (lhit l x e * f (r e) + lhit r x e * f (l e)) := by
  simp [incidenceW,ContinuousLinearMap.sum_apply,smul_eq_mul]

omit [Fintype R] [Fintype X] in
theorem lhit_nonneg (l : R → X) (x : X) (e : R) : 0 ≤ lhit l x e := by
  unfold lhit
  split <;> norm_num

omit [Fintype X] in
theorem incidenceDegree_nonneg (l r : R → X) (x : X) : 0 ≤ incidenceDegree l r x :=
  Finset.sum_nonneg fun e _ => add_nonneg (lhit_nonneg l x e) (lhit_nonneg r x e)

theorem incidenceVU (l r : R → X) (hD : ∀ x, 0 < incidenceDegree l r x) :
    (incidenceV l r).comp (incidenceU l r) = 1 + incidenceW l r := by
  ext f x
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply,Pi.add_apply,incidenceV_apply,incidenceU_apply,incidenceW_apply]
  have he (e : R) : (lhit l x e + lhit r x e) * (f (l e) + f (r e)) =
      (lhit l x e + lhit r x e) * f x +
        (lhit l x e * f (r e) + lhit r x e * f (l e)) := by
    by_cases hl : l e = x <;> by_cases hr : r e = x <;> simp [lhit,hl,hr] <;> ring
  simp_rw [he, Finset.sum_add_distrib, ← Finset.sum_mul]
  change (incidenceDegree l r x)⁻¹ * (incidenceDegree l r x * f x + _) = _
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (hD x).ne', one_mul]

omit [DecidableEq X] in
theorem incidenceU_norm (l r : R → X) : ‖incidenceU l r‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro e
  rw [incidenceU_apply, two_mul]
  exact (norm_add_le _ _).trans (add_le_add (norm_le_pi_norm f _) (norm_le_pi_norm f _))

theorem incidenceV_norm (l r : R → X) : ‖incidenceV l r‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr
  intro x
  rw [incidenceV_apply, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (incidenceDegree_nonneg _ _ _))]
  have hh : ‖∑ e, (lhit l x e + lhit r x e) * f e‖ ≤ incidenceDegree l r x * ‖f‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [incidenceDegree, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro e _
    have h := add_nonneg (lhit_nonneg l x e) (lhit_nonneg r x e)
    rw [norm_mul, Real.norm_of_nonneg h]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm f _) h
  refine (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (incidenceDegree_nonneg _ _ _))).trans ?_
  by_cases h0 : incidenceDegree l r x = 0
  · simp [h0]
  · rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]

theorem incidenceW_norm (l r : R → X) : ‖incidenceW l r‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr
  intro x
  rw [incidenceW_apply, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (incidenceDegree_nonneg _ _ _))]
  have hh : ‖∑ e, (lhit l x e * f (r e) + lhit r x e * f (l e))‖ ≤ incidenceDegree l r x * ‖f‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [incidenceDegree, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro e _
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Real.norm_of_nonneg (lhit_nonneg _ _ _),add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (norm_le_pi_norm f _) (lhit_nonneg _ _ _))
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm f _) (lhit_nonneg _ _ _))
  refine (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (incidenceDegree_nonneg _ _ _))).trans ?_
  by_cases h0 : incidenceDegree l r x = 0
  · simp [h0]
  · rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]


theorem incidenceUV_quadratic (l r : R → X) (z : R → ℝ) :
    (∑ e, z e * ((incidenceU l r).comp (incidenceV l r)) z e) =
      ∑ x, (incidenceDegree l r x)⁻¹ *
        (∑ e, (lhit l x e + lhit r x e) * z e)^2 := by
  classical
  let Vz := incidenceV l r z
  have he (e : R) : Vz (l e) + Vz (r e) =
      ∑ x, (lhit l x e + lhit r x e) * Vz x := by
    simp only [add_mul,Finset.sum_add_distrib, lhit, ite_mul,one_mul,zero_mul]
    simp
  simp only [ContinuousLinearMap.comp_apply,incidenceU_apply, ← show Vz = incidenceV l r z from rfl]
  simp_rw [he, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have hinner : (∑ e, z e * ((lhit l x e + lhit r x e) * Vz x)) =
      (∑ e, (lhit l x e + lhit r x e) * z e) * Vz x := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hinner]
  simp only [Vz,incidenceV_apply]
  ring

theorem incidenceUV_dissipative (l r : R → X) (x : EuclideanSpace ℝ R) :
    (0:ℝ) ≤ inner x (resourceOpEuclidean ((incidenceU l r).comp (incidenceV l r)) x) := by
  let z := resourceEuclidean.symm x
  rw [PiLp.inner_apply]
  change (0:ℝ) ≤ ∑ e, inner (x e)
    (resourceEuclidean (((incidenceU l r).comp (incidenceV l r)) z) e)
  simp only [resourceEuclidean_coord, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  change (0:ℝ) ≤ ∑ e, z e * ((incidenceU l r).comp (incidenceV l r)) z e
  rw [incidenceUV_quadratic]
  exact Finset.sum_nonneg fun v _ =>
    mul_nonneg (inv_nonneg.mpr (incidenceDegree_nonneg l r v)) (sq_nonneg _)


theorem incidence_semigroup [Nonempty X]
    (C : (R → ℝ) →L[ℝ] (R → ℝ)) (l r : R → X)
    (hdeg : ∀ x, 0 < incidenceDegree l r x) {S δ ρ : ℝ}
    (hS : 0 ≤ S) (hδ : 0 ≤ δ)
    (hρ : ‖C-(incidenceU l r).comp (incidenceV l r)‖ ≤ ρ)
    (hlink : ‖resourceOpEuclidean C -
      resourceOpEuclidean ((incidenceU l r).comp (incidenceV l r))‖ ≤ δ)
    (k : ℕ) :
    ∀ t ∈ Icc 0 S, ‖exp ℝ ((-t) • C)‖ ≤
      (∑ j ∈ Finset.range k, (S * (1+2*S) * ρ)^j * (1+2*S)) +
         Real.sqrt (Fintype.card R) * (S * δ)^k * Real.exp (S * δ) := by
  have h := resource_star_semigroup_bound C (incidenceU l r) (incidenceV l r)
    (incidenceW l r) (incidenceVU l r hdeg) (incidenceW_norm l r)
    (incidenceUV_dissipative l r) hS hδ hlink k
  let P := 1 + ‖incidenceU l r‖ * ‖incidenceV l r‖ * S
  have hP : P ≤ 1+2*S := by
    have hh := mul_le_mul (incidenceU_norm l r) (incidenceV_norm l r)
      (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    dsimp [P]
    simpa using add_le_add_left (mul_le_mul_of_nonneg_right hh hS) 1
  intro t ht
  refine (h t ht).trans (add_le_add_right (Finset.sum_le_sum ?_) _)
  intro j _
  have ha : 0 ≤ S * P := by dsimp [P]; positivity
  have hg : S * P * ‖C-(incidenceU l r).comp (incidenceV l r)‖ ≤ S * (1+2*S) * ρ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hP hS) hρ (norm_nonneg _) (by positivity)
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hg _) hP (by positivity) (by
    have hr0 : 0 ≤ ρ := (norm_nonneg _).trans hρ
    positivity)

end JSP960.BookPrivateCavity


module

public import BookPrivateCavityMixedSemigroup
public import Mathlib.Analysis.InnerProductSpace.PiL2
@[expose] public section

namespace JSP960.BookPrivateCavity
open NormedSpace Set
open scoped BigOperators

variable {R : Type*} [Fintype R]

noncomputable def resourceEuclidean : (R → ℝ) ≃L[ℝ] EuclideanSpace ℝ R :=
  (WithLp.linearEquiv 2 ℝ (R → ℝ)).symm.toContinuousLinearEquiv

@[simp] theorem resourceEuclidean_coord (x : R → ℝ) (i : R) :
    resourceEuclidean x i = x i := rfl

@[simp] theorem resourceEuclidean_symm_coord (x : EuclideanSpace ℝ R) (i : R) :
    resourceEuclidean.symm x i = x i := rfl

theorem resourceEuclidean_norm (x : R → ℝ) :
    ‖resourceEuclidean x‖ ≤ Real.sqrt (Fintype.card R) * ‖x‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  simp only [resourceEuclidean_coord]
  calc
    _ ≤ ∑ _i : R, ‖x‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) _
    _ = _ := by simp

theorem resourceEuclidean_symm_norm (x : EuclideanSpace ℝ R) :
    ‖resourceEuclidean.symm x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro i
  exact PiLp.norm_apply_le x i

noncomputable def resourceOpEuclidean :
    ((R → ℝ) →L[ℝ] (R → ℝ)) →ₐ[ℝ] (EuclideanSpace ℝ R →L[ℝ] EuclideanSpace ℝ R) where
  toFun T := resourceEuclidean.toContinuousLinearMap.comp (T.comp resourceEuclidean.symm.toContinuousLinearMap)
  map_one' := by ext x i; simp [ContinuousLinearMap.comp_apply]
  map_mul' T S := by
    ext x i
    change (resourceEuclidean (T (S (resourceEuclidean.symm x)))) i =
      (resourceEuclidean (T (resourceEuclidean.symm (resourceEuclidean (S (resourceEuclidean.symm x)))))) i
    rw [resourceEuclidean.symm_apply_apply]
  map_zero' := by ext x i; simp
  map_add' T S := by ext x i; simp [ContinuousLinearMap.comp_apply]
  commutes' r := by ext x i; simp [ContinuousLinearMap.comp_apply,Algebra.algebraMap_eq_smul_one]

theorem resourceOpEuclidean_continuous :
    Continuous (@resourceOpEuclidean R _) := by
  change Continuous (fun T : (R → ℝ) →L[ℝ] (R → ℝ) =>
    resourceEuclidean.toContinuousLinearMap.comp
      (T.comp resourceEuclidean.symm.toContinuousLinearMap))
  have hR : Continuous (fun T : (R → ℝ) →L[ℝ] (R → ℝ) =>
      ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ R) (R → ℝ) (R → ℝ) T
        resourceEuclidean.symm.toContinuousLinearMap) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ R) (R → ℝ) (R → ℝ)).continuous.clm_apply continuous_const
  exact (ContinuousLinearMap.compL ℝ _ _ _ _).continuous.comp hR


theorem resourceOpEuclidean_norm_ge (T : (R → ℝ) →L[ℝ] (R → ℝ)) :
    ‖T‖ ≤ Real.sqrt (Fintype.card R) * ‖resourceOpEuclidean T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have h : T x = resourceEuclidean.symm (resourceOpEuclidean T (resourceEuclidean x)) := by
    simp [resourceOpEuclidean, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [h]
  calc
    _ ≤ ‖resourceOpEuclidean T (resourceEuclidean x)‖ := resourceEuclidean_symm_norm _
    _ ≤ ‖resourceOpEuclidean T‖ * ‖resourceEuclidean x‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by
      calc
        _ ≤ ‖resourceOpEuclidean T‖ * (Real.sqrt (Fintype.card R) * ‖x‖) :=
          mul_le_mul_of_nonneg_left (resourceEuclidean_norm x) (norm_nonneg _)
        _ = _ := by ring


section PSD
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem dissipative_exp_norm (T : F →L[ℝ] F) (hT : ∀ x : F, (0:ℝ) ≤ inner ℝ x (T x))
    {s : ℝ} (hs : 0 ≤ s) : ‖exp ((-s) • T)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  let u (t : ℝ) := (exp (t • (-T))) x
  have hu (t : ℝ) : HasDerivAt u (-(T (u t))) t := by
    have hd := (hasDerivAt_exp_smul_const' (-T) t).clm_apply (hasDerivAt_const t x)
    simp only [map_zero, add_zero] at hd
    exact hd
  let J : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ
  have hder (t : ℝ) : HasDerivAt (fun t => ‖u t‖^2) (-2 * inner ℝ (u t) (T (u t))) t := by
    have hd := ((J.hasFDerivAt.comp_hasDerivAt t (hu t)).clm_apply (hu t))
    convert hd using 1
    · funext v
      exact (real_inner_self_eq_norm_sq _).symm
    · change _ = inner ℝ (-(T (u t))) (u t) + inner ℝ (u t) (-(T (u t)))
      rw [inner_neg_left,inner_neg_right,real_inner_comm (u t) (T (u t))]
      ring
  have hc : Antitone (fun t => ‖u t‖^2) := by
    rw [← antitoneOn_univ]
    apply antitoneOn_of_deriv_nonpos convex_univ
    · exact fun t _ => (hder t).continuousAt.continuousWithinAt
    · exact fun t _ => (hder t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hder t).deriv]
      linarith [hT (u t)]
  have hh := hc hs
  have h0 : u 0 = x := by simp [u, one_apply_eq_self]
  dsimp only at hh
  rw [h0] at hh
  simpa [u,smul_neg,neg_smul] using
    (show ‖u s‖ ≤ ‖x‖ from by nlinarith [norm_nonneg (u s), norm_nonneg x])

end PSD


/-- All norm transport and perturbation constants are now explicit on
the same finite resource-indexed operator. -/
theorem resource_star_semigroup_bound {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X]
    (C : (R → ℝ) →L[ℝ] (R → ℝ))
    (U : X →L[ℝ] (R → ℝ)) (V : (R → ℝ) →L[ℝ] X)
    (W : X →L[ℝ] X) (hM : V.comp U = 1 + W) (hW : ‖W‖ ≤ 1)
    (hPos : ∀ x : EuclideanSpace ℝ R, (0:ℝ) ≤ inner ℝ x (resourceOpEuclidean (U.comp V) x))
    {S δ : ℝ} (hS : 0 ≤ S) (hδ : 0 ≤ δ)
    (hsmall : ‖resourceOpEuclidean C - resourceOpEuclidean (U.comp V)‖ ≤ δ) (k : ℕ) :
    let P := 1 + ‖U‖ * ‖V‖ * S
    ∀ t ∈ Icc 0 S, ‖exp ((-t) • C)‖ ≤
      (∑ j ∈ Finset.range k, (S * P * ‖C-U.comp V‖)^j * P) +
         Real.sqrt (Fintype.card R) * (S * δ)^k * Real.exp (S * δ) := by
  let P := 1 + ‖U‖ * ‖V‖ * S
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hA : ∀ s ∈ Icc 0 S, ‖exp (s • (-(U.comp V)))‖ ≤ P := by
    intro s hs
    rw [smul_neg, ← neg_smul]
    refine (star_exp_norm_markov U V W hM hW hs.1).trans ?_
    exact add_le_add_right (mul_le_mul_of_nonneg_left hs.2 (by positivity)) _
  have hB : ∀ s ∈ Icc 0 S, ‖exp (s • resourceOpEuclidean (-(U.comp V)))‖ ≤ 1 := by
    intro s hs
    rw [map_neg, smul_neg, ← neg_smul]
    exact dissipative_exp_norm _ hPos hs.1
  have hd : ‖resourceOpEuclidean (-C) - resourceOpEuclidean (-(U.comp V))‖ ≤ δ := by
    simpa only [map_neg,neg_sub_neg, norm_sub_rev] using hsmall
  have h := mixed_star_semigroup_bound resourceOpEuclidean resourceOpEuclidean_continuous
    (-(U.comp V)) (-C) hS hP (Real.sqrt_nonneg _) hδ resourceOpEuclidean_norm_ge hA hB hd k
  simpa only [smul_neg,← neg_smul,neg_sub_neg,norm_sub_rev] using h

end JSP960.BookPrivateCavity


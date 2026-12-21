module

public import TrueFourCycleEffectiveDysonInterior
public import BookPrivateCavityPhysicalLinkDrift
@[expose] public section

/-! Row/column interpolation for the signed, time-dependent
perturbation of an effective anchor link. The weighted links need
not stay symmetric: the two cavity-tail roles are different. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity
open scoped BigOperators
noncomputable section

variable {R : Type*} [Fintype R] [DecidableEq R]

theorem signed_operator_absolute_row_column (A : EucOp R) {H : ℝ}
    (hH : 0 ≤ H)
    (hRow : ∀ i, ∑ j, |A (EuclideanSpace.single j 1) i| ≤ H)
    (hCol : ∀ j, ∑ i, |A (EuclideanSpace.single j 1) i| ≤ H) :
    ‖A‖ ≤ H := by
  let W (i j : R) := |A (EuclideanSpace.single j 1) i|
  apply ContinuousLinearMap.opNorm_le_bound _ hH
  intro f
  have hb (i : R) : (A f i)^2 ≤ H*∑ j,W i j*(f j)^2 := by
    rw [eucOperator_expand]
    let w (j : R) := Real.sqrt (W i j)
    have hw (j : R) : (w j)^2 = W i j := Real.sq_sqrt (abs_nonneg _)
    have hAbs : |∑ j,(A (EuclideanSpace.single j 1)) i*f j| ≤
        ∑ j,W i j*|f j| := by
      simpa only [abs_mul,W] using
        Finset.abs_sum_le_sum_abs (fun j => (A (EuclideanSpace.single j 1)) i*f j) Finset.univ
    have hSq : (∑ j,(A (EuclideanSpace.single j 1)) i*f j)^2 ≤
        (∑ j,W i j*|f j|)^2 := by
      have hh := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
      rwa [sq_abs] at hh
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun j => w j*|f j|)
    have hExpand : (∑ j,w j*(w j*|f j|)) = ∑ j,W i j*|f j| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc,← pow_two,hw]
    simp_rw [hExpand,mul_pow,hw,sq_abs] at hc
    have hn : 0 ≤ ∑ j,W i j*(f j)^2 :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    exact hSq.trans (hc.trans (mul_le_mul_of_nonneg_right (hRow i) hn))
  have hSq : ‖A f‖^2 ≤ H^2*‖f‖^2 := by
    rw [euclidean_norm_sq (A f),euclidean_norm_sq f]
    calc
      _ ≤ ∑ i,H*∑ j,W i j*(f j)^2 := Finset.sum_le_sum (fun i _ => hb i)
      _ = H*∑ j,(∑ i,W i j)*(f j)^2 := by
        rw [← Finset.mul_sum,Finset.sum_comm]
        simp_rw [Finset.sum_mul]
      _ ≤ H*∑ j,H*(f j)^2 := by
        apply mul_le_mul_of_nonneg_left _ hH
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_right (hCol j) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, ← mul_assoc, pow_two]
  rw [← mul_pow] at hSq
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hH (norm_nonneg _)) hSq

theorem directed_tail_two_profile_relative {x y ε : ℝ}
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hx : |x-1| ≤ ε) (hy : |y-1| ≤ ε) :
    |x*y-1| ≤ 3*ε := by
  rw [show x*y-1=(x-1)+(y-1)+(x-1)*(y-1) by ring]
  calc
    _ ≤ |x-1|+|y-1|+|(x-1)*(y-1)| :=
      (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ ε+ε+ε*ε := by
      rw [abs_mul]
      exact add_le_add (add_le_add hx hy) (mul_le_mul hx hy (abs_nonneg _) hε)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hε₁ hε]

theorem effective_weighted_link_op_perturbation (A B : EucOp R)
    (x y : R → R → ℝ) {ε H : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hH : 0 ≤ H)
    (hB : ∀ i j, 0 ≤ B (EuclideanSpace.single j 1) i)
    (hRow : ∀ i, ∑ j,B (EuclideanSpace.single j 1) i ≤ H)
    (hCol : ∀ j, ∑ i,B (EuclideanSpace.single j 1) i ≤ H)
    (hAx : ∀ i j, |x i j-1| ≤ ε) (hAy : ∀ i j, |y i j-1| ≤ ε)
    (hA : ∀ i j, A (EuclideanSpace.single j 1) i =
      B (EuclideanSpace.single j 1) i*x i j*y i j) :
    ‖A-B‖ ≤ 3*ε*H := by
  have hEntry (i j : R) : |(A-B) (EuclideanSpace.single j 1) i| ≤
      (3*ε)*(B (EuclideanSpace.single j 1) i) := by
    change |A (EuclideanSpace.single j 1) i-B (EuclideanSpace.single j 1) i| ≤ _
    rw [hA,show B (EuclideanSpace.single j 1) i*x i j*y i j-B (EuclideanSpace.single j 1) i =
      (x i j*y i j-1)*(B (EuclideanSpace.single j 1) i) by ring,abs_mul,abs_of_nonneg (hB i j)]
    exact mul_le_mul_of_nonneg_right (directed_tail_two_profile_relative hε hε₁ (hAx i j) (hAy i j))
      (hB i j)
  apply signed_operator_absolute_row_column _ (by positivity)
  · intro i
    refine (Finset.sum_le_sum (fun j _ => hEntry i j)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hRow i) (by positivity)
  · intro j
    refine (Finset.sum_le_sum (fun i _ => hEntry i j)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hCol j) (by positivity)

end
end JSP960.TrueFourCycle

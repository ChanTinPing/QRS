module

public import SignedLaw
@[expose] public section

/-! # Fixed-field translation in the finite signed model

For each fixed second field the marginal density is given by a partition
ratio even at labels of zero prior mass. The conditional integral is a
Bochner integral for the actual conditional Gaussian law.
-/

namespace QuantitativeSigned
open GaussianPairLaw SignedProof MeasureTheory Real
noncomputable section

variable {U I : Type} [Fintype U] [Fintype I] (m : Model U I)

/-- Density of the second label relative to its untilted law `m.w Y`. -/
def density (a : ℝ) (X Y : Space I) (j : U) :=
  (∑ u, m.w X u * exp (a * -m.q u j)) /
    Covariance.norm (Covariance.base (m.w X) (m.w Y)) (fun s => -Covariance.overlap m.q s) a

theorem density_eq (a : ℝ) (X Y : Space I) (j : U) :
    density m a X Y j * m.w Y j = ∑ u, m.P a (X,Y) (u,j) := by
  unfold density
  rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold Model.P Covariance.thermal Covariance.law Covariance.ray Covariance.base Covariance.overlap
  dsimp only
  ring

theorem density_mass (a : ℝ) (X Y : Space I) (j : U) :
    density m a X Y j * m.w Y j =
      GaussianMeasure.marginal m.p m.p m.A 0 (m.dot Y) m.q m.v a j X :=
  (density_eq m a X Y j).trans (m.marginal_eq a (X,Y) j).symm

/-- (8). The shift in the first field depends on the label being summed. -/
theorem shift {a r : ℝ} (ha : 0 ≤ a) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hk : a < m.v * (1 - r ^ 2)) (X Y : Space I) :
    (∑ j, density m a (X + fun i => (1 - r ^ 2) * m.A j i) Y j * m.w Y j) ≤ 1 := by
  simp_rw [density_mass, ← noise_coe hr]
  rw [← noise_coe hr] at hk
  unfold GaussianMeasure.marginal
  simp_rw [GaussianMeasure.total_shift m.p m.p m.A m.A 0 (m.dot Y) m.q
    (fun _ _ => rfl) m.v a (noise r) X]
  exact GaussianShift.gaussian_shift m.hp m.ht m.hp m.ht (GaussianMeasure.field m.A 0 X)
    (m.dot Y) m.q m.v ha hk

theorem exp_mean (a r : ℝ) (X Y : Space I) :
    m.E a r (X,Y) = ∑ j, exp (∑ i, m.A j i * (X i - r * Y i)) *
      (density m a X Y j * m.w Y j) := by
  unfold Model.E Covariance.mean
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have ht : m.T r (X,Y) j = ∑ i, m.A j i * (X i - r * Y i) :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  dsimp only
  rw [density_eq, ← Finset.sum_mul, ht, mul_comm]

def translated (a r : ℝ) (Y X : Space I) :=
  ∑ j, exp ((1 - r ^ 2) * (∑ i, m.A j i ^ 2) / 2) *
    (density m a (X + fun i => (1 - r ^ 2) * m.A j i) Y j * m.w Y j)

/-- (7). Every second field is allowed. The identity itself needs no small tilt. -/
theorem translate (a : ℝ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (Y : Space I) :
    Integrable (fun X => m.E a r (X,Y)) (conditional r Y) ∧
    Integrable (translated m a r Y) (conditional r Y) ∧
    (∫ X, m.E a r (X,Y) ∂conditional r Y) =
      ∫ X, translated m a r Y X ∂conditional r Y := by
  have he := noise_coe (Set.Ico_subset_Icc_self hr)
  have hn : noise r ≠ 0 := by
    have h : 0 < (noise r : ℝ) := by nlinarith [hr.1, hr.2]
    exact_mod_cast h.ne'
  let R := fun j X => density m a X Y j * m.w Y j
  have hn' (j : U) (X : Space I) : 0 ≤ R j X := by
    unfold R
    rw [density_eq]
    exact Finset.sum_nonneg fun _ _ => m.pos a (X,Y) _
  have hm (j : U) : Measurable (R j) := by
    have hc := m.prob_cont a
    unfold R
    simp_rw [density_eq]
    exact (show Continuous (fun X => ∑ u, m.P a (X,Y) (u,j)) by
      exact continuous_finsetSum _ fun u _ => (hc (u,j)).comp (continuous_id.prodMk continuous_const)
      ).measurable
  let S := fun j (X : Space I) => R j (X + fun i => (noise r : ℝ) * m.A j i)
  have hi (j : U) : Integrable (S j) (conditional r Y) := by
    have hmeas : Measurable (S j) := (hm j).comp (by fun_prop)
    unfold conditional
    refine .of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun X => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hn' j _)]
    unfold R
    rw [density_eq]
    let z : Pair I := (X + fun i => (noise r : ℝ) * m.A j i, Y)
    have ht := m.sum_one a z
    rw [Fintype.sum_prod_type, Finset.sum_comm] at ht
    exact (Finset.single_le_sum (f := fun k => ∑ u, m.P a z (u,k))
      (fun k _ => Finset.sum_nonneg fun u _ => m.pos a z (u,k))
      (Finset.mem_univ j)).trans ht.le
  have hs j := GaussianMeasure.shift_nonneg (r • Y) (m.A j) hn (R j) (hm j) (hn' j) (hi j)
  let c := fun j => exp (∑ i, (noise r : ℝ) * m.A j i ^ 2 / 2)
  have ht (X : Space I) : translated m a r Y X = ∑ j, c j * S j X := by
    simp only [translated, S, R, c, he, ← Finset.sum_div, ← Finset.mul_sum]
  have hl (X : Space I) : m.E a r (X,Y) =
      ∑ j, exp (∑ i, m.A j i * (X i - (r • Y) i)) * R j X := exp_mean m a r X Y
  rw [show translated m a r Y = _ from funext ht]
  simp_rw [hl]
  have hj (j) := (hi j).const_mul (c j)
  unfold conditional at hj ⊢
  refine ⟨integrable_finsetSum _ (fun j _ => (hs j).1),
    integrable_finsetSum _ (fun j _ => hj j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => (hs j).1), integral_finsetSum _ (fun j _ => hj j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  exact (hs j).2

/-- Conditional exponential moment at each fixed second field. -/
theorem conditional_bound {a r : ℝ} (ha : 0 ≤ a) (hr : r ∈ Set.Ico (0 : ℝ) 1)
    (hk : a < m.v * (1 - r ^ 2)) (Y : Space I) :
    (∫ X, m.E a r (X,Y) ∂conditional r Y) ≤ √(exp 1) := by
  obtain ⟨_, hi, he⟩ := translate m a hr Y
  rw [he]
  have ht (X : Space I) : translated m a r Y X ≤ √(exp 1) := by
    unfold translated
    calc
      _ ≤ ∑ j, √(exp 1) * (density m a (X + fun i => (1-r^2) * m.A j i) Y j * m.w Y j) := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ ?_
        · rw [← exp_half]
          apply exp_le_exp.mpr
          have hs : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
          nlinarith only [mul_le_mul_of_nonneg_left (m.hA j) hs, sq_nonneg r]
        · rw [density_eq]
          exact Finset.sum_nonneg fun _ _ => m.pos a _ _
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right (sqrt_nonneg _) (shift m ha (Set.Ico_subset_Icc_self hr) hk X Y)
  unfold conditional at *
  simpa using integral_mono hi (integrable_const (√(exp 1))) ht

end
end QuantitativeSigned

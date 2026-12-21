module

public import FVCompareProduct
public import GaussianFloor
public import FinitePositivity
@[expose] public section

/-!
# Applying the comparison to a finite spin image

The untouched part of the Hamiltonian is always absorbed into the prior.
After all coordinates have been replaced, condition on the original
variables and extract the same Gaussian amplitude on every edge.
-/

namespace FVCompare
open MeasureTheory Real FiniteField GaussianFloor
noncomputable section

variable {U E : Type} [Fintype U] [Fintype E]

private theorem split_ray (p : U → ℝ) {g h w : U → ℝ} {v : ℝ}
    (he : ∀ u, w u = h u + v * g u) :
    Covariance.law p w 1 = Covariance.law (Covariance.ray p h 1) g v := by
  have hh : Covariance.ray p w 1 = Covariance.ray (Covariance.ray p h 1) g v := by
    funext u
    simp only [Covariance.ray, one_mul, he, exp_add, mul_assoc]
  funext u
  simp only [Covariance.law, Covariance.norm, hh]

def test (p : U → ℝ) (A : U → E → ℝ) (c : E → ℝ) (f : U × U → ℝ) (x : E → ℝ) :=
  pair (tilt p A 1 (diag c x)) f

variable {p : U → ℝ} {A B : U → E → ℝ} {c : E → ℝ} {f : U × U → ℝ}

private theorem test_bound (hp : ∀ u, 0 ≤ p u) (hn : ∑ u, p u ≠ 0)
    (hf : ∀ z, |f z| ≤ 1) (x : E → ℝ) : |test p A c f x| ≤ 1 := by
  have h := Covariance.base_nonneg (tilt_nonneg hp A (diag c x)) (tilt_nonneg hp A (diag c x))
  have ht := Covariance.base_total (tilt_total hp hn A (diag c x)) (tilt_total hp hn A (diag c x))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans_eq ht)
  intro z _
  rw [abs_mul, abs_of_nonneg (h z)]
  exact mul_le_of_le_one_right (h z) (hf z)

private theorem test_smooth [DecidableEq E] (hp : ∀ u, 0 ≤ p u) (hn : ∑ u, p u ≠ 0)
    (hA : ∀ u e, |A u e| ≤ 1) (hf : ∀ z, |f z| ≤ 1)
    (x : E → ℝ) (i : E) :
    ∃ F, Smooth F ∧ ∀ t, test p A c f (Function.update x i t) = F (c i*t) := by
  let h (u : U) := ∑ e ∈ Finset.univ.erase i, c e * x e * A u e
  let w := Covariance.ray p h 1
  have hw : ∀ u, 0 ≤ w u := fun u => mul_nonneg (hp _) (exp_pos _).le
  have ht : ∑ u, w u ≠ 0 := (Covariance.norm_pos hp hn h 1).ne'
  refine ⟨_, smooth (g := fun u => A u i) hw ht (fun u => hA u i) hf, ?_⟩
  intro t
  unfold test tilt
  apply congrArg (fun y => pair y f)
  apply split_ray
  intro u
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), diag_apply, Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by
    rw [diag_apply, Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem conditional {a τ v : ℝ} (r : ℝ → ℝ)
    (hp : ∀ u, 0 ≤ p u) (hn : ∑ u, p u ≠ 0)
    (hτ : 0 < τ) (ha : 0 < a) (hle : ∀ i, a ≤ c i)
    (hs : ∀ u i, τ * a * A u i = v * B u i)
    (hB : ∀ u, ∑ i, (B u i)^2 ≤ 1) (hv : 0 < v) (x : E → ℝ) :
    (∫ g, test p A c (negQ B) (fun i => r (x i) + τ*g i) ∂std E) ≤ Scales.D v := by
  let h (u : U) := ∑ e, c e * r (x e) * A u e
  let w := Covariance.ray p h 1
  have hw : ∀ u, 0 ≤ w u := fun u => mul_nonneg (hp _) (exp_pos _).le
  have ht : ∑ u, w u ≠ 0 := (Covariance.norm_pos hp hn h 1).ne'
  let d (i : E) := τ * c i
  have hc (i : E) : (τ*a)^2 ≤ (d i)^2 :=
    pow_le_pow_left₀ (mul_pos hτ ha).le (mul_le_mul_of_nonneg_left (hle i) hτ.le) _
  refine le_trans (le_of_eq ?_) (extract LocalField.positive hw ht
    (b := fun _ => τ*a) (c := d) hc hs hB hv)
  unfold annealed
  apply integral_congr_ae
  refine ae_of_all _ fun g => ?_
  unfold test tilt
  apply congrArg (fun y => pair y (negQ B))
  apply split_ray
  intro u
  rw [one_mul]
  unfold h
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by
    rw [diag_apply, diag_apply]
    unfold d
    ring

theorem image_comparison {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {r : ℝ → ℝ} {τ K a b v : ℝ} (hr : Shrink ν r τ K)
    (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν)
    (hp : ∀ u, 0 ≤ p u) (hn : ∑ u, p u ≠ 0)
    (hA : ∀ u e, |A u e| ≤ 1) (ha : 0 < a) (hc : ∀ i, a ≤ c i ∧ c i ≤ b)
    (hs : ∀ u i, τ * a * A u i = v * B u i)
    (hB : ∀ u, ∑ i, (B u i)^2 ≤ 1) (hv' : 0 < v) :
    (∫ x, test p A c (negQ B) x ∂Measure.pi (fun _ : E => ν)) ≤
      Scales.D v + price ν r τ * Fintype.card E * b^3 := by
  classical
  have hneg (z : U × U) : |negQ B z| ≤ 1 := by
    unfold negQ
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [(abs_le.mp (LocalField.norm_q hB z.1 z.2)).1]) zero_le_one
  have hM : Measurable (test p A c (negQ B)) :=
    (pair_measurable p A (negQ B)).comp (diag c).continuous.measurable
  exact replace_all hr hi hm hv hM (test_bound hp hn hneg)
    (c := c) (fun i => ⟨ha.le.trans (hc i).1, (hc i).2⟩)
    (test_smooth hp hn hA hneg)
    (conditional r hp hn hr.pos ha (fun i => (hc i).1) hs hB hv')

end
end FVCompare

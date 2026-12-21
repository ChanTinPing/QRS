module

public import TransitivePairs
public import IndependentWeights
@[expose] public section

/-! # The overlap and spin-glass susceptibility with arbitrary independent weights -/

namespace QuantitativePairs
open MeasureTheory SpinChain FiniteField GaussianFloor Transitive
noncomputable section

variable {L : ℕ} {β σ : ℝ}

theorem overlap_sq (z : Spin L × Spin L) :
    overlap z ^ 2 = (∑ i : Fin L, ∑ j : Fin L, two i j z) / (L : ℝ)^2 := by
  rw [overlap_mean, div_pow, sq (∑ i : Fin L, site z i), Finset.sum_mul]
  simp only [two, Finset.mul_sum]

/-- The two replicas are independent at fixed disorder. -/
theorem fixed (p : Spin L → ℝ) :
    pair p (fun z => overlap z ^ 2) =
      (∑ i : Fin L, ∑ j : Fin L, (∑ x, p x * bond x (i,j))^2) / (L : ℝ)^2 := by
  simp only [two_point]
  unfold pair Covariance.mean
  simp only [overlap_sq, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

def G (periodic : Bool) (β σ : ℝ) (p : Spin L → ℝ) (i j : Fin L) :=
  disorderSquare (fun g => Covariance.law p (energy periodic σ g) β) (fun x => bond x (i,j))

theorem G_eq (periodic : Bool) (β σ : ℝ) (p : Spin L → ℝ) (i j : Fin L) :
    G periodic β σ p i j = expect periodic β σ p (two i j) := by
  rw [expect_energy]
  exact integral_congr_ae (ae_of_all _ fun g => two_point
    (Covariance.law p (energy periodic σ g) β) i j)

theorem G_bound (periodic : Bool) (β σ : ℝ) {p : Spin L → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0) (i j : Fin L) :
    G periodic β σ p i j ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun _ => sq_nonneg _),?_⟩
  let : MeasurableSpace (Spin L) := ⊤
  let : MeasurableSingletonClass (Spin L) := ⟨fun _ => trivial⟩
  obtain ⟨ν, hν, htest⟩ := replica_law hp hn bond (amplitude periodic β σ)
  have he : G periodic β σ p i j = ∫ z, two i j z ∂ν :=
    (G_eq periodic β σ p i j).trans (htest _).symm
  rw [he]
  refine (integral_mono Integrable.of_finite (integrable_const (1:ℝ)) (fun z => ?_)).trans_eq
    (by simp)
  exact (le_abs_self (two i j z)).trans_eq (by rw [two,abs_mul,abs_site,abs_site,one_mul])

theorem susceptibility (periodic : Bool) (β σ : ℝ) (p : Spin L → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0) :
    expect periodic β σ p (fun z => overlap z ^ 2) =
      (∑ i : Fin L, ∑ j : Fin L, G periodic β σ p i j) / (L : ℝ)^2 := by
  let : MeasurableSpace (Spin L) := ⊤
  let : MeasurableSingletonClass (Spin L) := ⟨fun _ => trivial⟩
  obtain ⟨ν, hν, htest⟩ := replica_law hp hn bond (amplitude periodic β σ)
  have he (f) : expect periodic β σ p f = ∫ z, f z ∂ν := (htest f).symm
  simp only [G_eq, he, overlap_sq]
  rw [integral_div, integral_finsetSum _ (fun i _ => Integrable.of_finite)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => Integrable.of_finite)

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]

theorem G_integrable (periodic : Bool) (β σ : ℝ)
    {p : S → Spin L → ℝ} (hp : ∀ x, Measurable (fun ω => p ω x))
    (hv : ∀ᵐ ω ∂μ, (∀ x, 0 ≤ p ω x) ∧ ∑ x, p ω x ≠ 0) (i j : Fin L) :
    Integrable (fun ω => G periodic β σ (p ω) i j) μ := by
  have hm : Measurable (fun ω => G periodic β σ (p ω) i j) := by
    simp only [G_eq]
    exact expect_measurable periodic β σ hp _
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [hv] with ω hω
  have h := G_bound periodic β σ hω.1 hω.2 i j
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

/-- Average over the weights as well as the internal Gaussian field. -/
theorem susceptibility_independent (periodic : Bool) (β σ : ℝ)
    (μ : Measure S) [IsProbabilityMeasure μ]
    (p : S → Spin L → ℝ) (hp : ∀ x, Measurable (fun ω => p ω x))
    (hv : ∀ᵐ ω ∂μ, (∀ x, 0 ≤ p ω x) ∧ ∑ x, p ω x ≠ 0) :
    (∫ ω, expect periodic β σ (p ω) (fun z => overlap z ^ 2) ∂μ) =
      (∑ i : Fin L, ∑ j : Fin L, ∫ ω, G periodic β σ (p ω) i j ∂μ) / (L : ℝ)^2 := by
  have he := integral_congr_ae (hv.mono fun ω hω =>
    susceptibility periodic β σ (p ω) hω.1 hω.2)
  have hi := G_integrable periodic β σ hp hv
  rw [he, integral_div, integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => hi i j))]
  congr 1
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => hi i j)

end
end QuantitativePairs

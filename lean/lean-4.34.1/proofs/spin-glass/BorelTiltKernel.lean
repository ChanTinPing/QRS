module

public import BorelTiltApprox
@[expose] public section

/-! # The normalized linear tilt and its two-replica integral -/

namespace BorelTilt
open MeasureTheory Filter Topology Real
noncomputable section

variable {I : Type} [Fintype I] {Ω : Type*} [MeasurableSpace Ω]

def weight (v : ℝ) (x u : I → ℝ) : ℝ := exp (v * ∑ i, x i * u i)

def overlap (u w : I → ℝ) := ∑ i, w i * u i

def partition (μ : Measure Ω) (A : Ω → I → ℝ) (v : ℝ) (x : I → ℝ) :=
  ∫ u, weight v x (A u) ∂μ

def density (μ : Measure Ω) (A : Ω → I → ℝ) (v : ℝ) (x : I → ℝ) (u : Ω) :=
  weight v x (A u) / partition μ A v x

def pair (μ : Measure Ω) (A : Ω → I → ℝ) (v : ℝ) (x : I → ℝ) (f : ℝ → ℝ) :=
  ∫ z, density μ A v x z.1 * density μ A v x z.2 * f (overlap (A z.1) (A z.2)) ∂μ.prod μ

def kernel (v : ℝ) (x : I → ℝ) (f : ℝ → ℝ) (z : (I → ℝ) × (I → ℝ)) :=
  weight v x z.1 * weight v x z.2 * f (overlap z.1 z.2)

theorem continuous_kernel (v : ℝ) (x : I → ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (kernel v x f) := by unfold kernel weight overlap; fun_prop

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → I → ℝ}

theorem partition_squared (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → I → ℝ) (v : ℝ) (x : I → ℝ) :
    (partition μ A v x)^2 =
      ∫ z, weight v x (A z.1) * weight v x (A z.2) ∂μ.prod μ := by
  rw [integral_prod_mul (fun u => weight v x (A u)) (fun u => weight v x (A u)), sq]
  rfl

theorem partition_pos (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    (v : ℝ) (x : I → ℝ) : 0 < partition μ A v x := by
  have h : 0 < (partition μ A v x)^2 := by
    rw [partition_squared]
    exact pair_positive hA hb
      (f := fun z => weight v x z.1 * weight v x z.2)
      (by unfold weight; fun_prop) (fun z => mul_pos (exp_pos _) (exp_pos _))
  exact lt_of_le_of_ne (integral_nonneg fun _ => (exp_pos _).le)
    (Ne.symm (show partition μ A v x ≠ 0 by intro he; simp [he] at h))

theorem density_total (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    (v : ℝ) (x : I → ℝ) : (∫ u, density μ A v x u ∂μ) = 1 := by
  unfold density
  rw [integral_div]
  exact div_self (partition_pos hA hb v x).ne'

omit [IsProbabilityMeasure μ] in
theorem pair_ratio (μ : Measure Ω) (A : Ω → I → ℝ) (v : ℝ) (x : I → ℝ) (f : ℝ → ℝ) :
    pair μ A v x f = (∫ z, kernel v x f (A z.1, A z.2) ∂μ.prod μ) /
      (partition μ A v x)^2 := by
  rw [pair, ← integral_div]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  unfold kernel density
  ring

theorem pair_pos (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    (v : ℝ) (x : I → ℝ) {f : ℝ → ℝ} (hf : Continuous f) (hp : ∀ t, 0 < f t) :
    0 < pair μ A v x f := by
  rw [pair_ratio]
  exact div_pos (pair_positive hA hb (continuous_kernel v x hf)
    (fun _ => mul_pos (mul_pos (exp_pos _) (exp_pos _)) (hp _)))
    (pow_pos (partition_pos hA hb v x) _)

theorem pair_tendsto (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    (v : ℝ) (x : I → ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun n => pair μ (approx hA n) v x f) atTop (𝓝 (pair μ A v x f)) := by
  simp_rw [pair_ratio]
  refine (pair_limit hA hb (continuous_kernel v x hf)).div ?_
    (pow_pos (partition_pos hA hb v x) 2).ne'
  simp_rw [partition_squared]
  exact pair_limit hA hb (f := fun z => weight v x z.1 * weight v x z.2)
    (by unfold weight; fun_prop)

end
end BorelTilt

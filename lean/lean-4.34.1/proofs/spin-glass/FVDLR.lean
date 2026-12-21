module

public import FVDLRTransport
@[expose] public section

/-!
# The finite-region conditional equations

For every finite region the explicit normalized kernel gives conditional
probabilities against all exterior measurable integrable tests. The empty
region is allowed. Fields converge simultaneously in distance order.
-/

namespace FVGibbs
open MeasureTheory Filter Real
open InfiniteExterior (Ω)
open scoped Topology
noncomputable section

variable {β σ : ℝ} {ω : Ω} {Λ : Finset ℤ} {p : State}

private theorem kernel_integrable (β σ : ℝ) (ω : Ω) (u : Pattern Λ)
    {g : Config → ℝ} (hi : Integrable g (p : Measure Config)) :
    Integrable (fun s => g s * gamma β σ ω Λ s u) (p : Measure Config) := by
  apply hi.norm.mono' (hi.aestronglyMeasurable.mul (gamma_meas β σ ω Λ u).aestronglyMeasurable)
  refine ae_of_all _ fun s => ?_
  change ‖g s * gamma β σ ω Λ s u‖ ≤ ‖g s‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (gamma_pos _ _ _ _ _ _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (gamma_le _ _ _ _ _ _)

private theorem slice_integrable (u : Pattern Λ) {g : Config → ℝ}
    (hi : Integrable g (p : Measure Config)) :
    Integrable (fun s => if restrictSpin Λ s = u then g s else 0) (p : Measure Config) := by
  convert! hi.indicator (restrict_event Λ u) using 1
  funext s
  simp only [Set.indicator, Set.mem_ofPred_eq]
  split_ifs <;> rfl

/-- Sum the bounded kernel factors over the second pattern. -/
theorem dlr_of_balance (hf : Fields β σ ω p) (hb : ∀ i, Balance β σ ω p i)
    (T : Finset ℤ) : DLR β σ ω T p := by
  intro u g hg hm hi
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl fun v _ => cross_patterns hf hb hg hm u v
  rw [← integral_finsetSum _ (fun v _ => slice_integrable u (kernel_integrable β σ ω v hi)),
    ← integral_finsetSum _ (fun v _ => slice_integrable v (kernel_integrable β σ ω u hi))] at ht
  refine Eq.trans ?_ (ht.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun s => ?_)
    by_cases h : restrictSpin T s = u
    · simp only [h, ite_true, ← Finset.mul_sum, gamma_total, mul_one]
    · simp [h]
  · exact integral_congr_ae (ae_of_all _ fun s => by simp)

/-- Single-site balance implies all finite-region equations. -/
theorem gibbs_of_balance (hf : Fields β σ ω p) (hb : ∀ i, Balance β σ ω p i) :
    Gibbs β σ ω p := ⟨hf, hb, dlr_of_balance hf hb⟩

theorem reverse_gibbs (h : Gibbs β σ ω p) : Gibbs β σ ω (reverse p) :=
  gibbs_of_balance h.fields.turn fun i => (h.balance i).turn h.fields

theorem Gibbs.exterior (h : Gibbs β σ ω p) :
    ∀ᵐ s ∂(p : Measure Config), ∀ (T : Finset ℤ) (i : ℤ),
      Tendsto (fun r => exteriorTrunc β σ ω T i r s) atTop
        (𝓝 (FVGibbs.exterior β σ ω T i s)) ∧
      localField β σ ω i s = FVGibbs.exterior β σ ω T i s +
        ∑ j : T, interaction β σ ω i j * spin s j := by
  filter_upwards [h.fields] with s hs
  exact fun T i => exterior_limit β σ ω T i s (hs i)

theorem DLR.integral (h : DLR β σ ω Λ p) (f : Pattern Λ → ℝ)
    {g : Config → ℝ} (hg : Outside Λ g) (hm : Measurable g)
    (hi : Integrable g (p : Measure Config)) :
    (∫ s, g s * f (restrictSpin Λ s) ∂(p : Measure Config)) =
      ∫ s, g s * (∑ u, gamma β σ ω Λ s u * f u) ∂(p : Measure Config) := by
  have hh (u : Pattern Λ) :=
    congrArg (fun t => t * f u) (h u g hg hm hi)
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl fun u _ => hh u
  simp only [← integral_mul_const] at ht
  rw [← integral_finsetSum _ (fun u _ => (slice_integrable u hi).mul_const (f u)),
    ← integral_finsetSum _ (fun u _ => (kernel_integrable β σ ω u hi).mul_const (f u))] at ht
  refine Eq.trans ?_ (ht.trans ?_)
  · exact integral_congr_ae (ae_of_all _ fun s => by simp [ite_mul])
  · exact integral_congr_ae (ae_of_all _ fun s => by simp [Finset.mul_sum, mul_assoc])

end
end FVGibbs

module

public import Order
@[expose] public section

/-!
# Independent random weights

The weights may be random on an arbitrary probability space. Integrating
the inner, normalized two-replica expectation against this extra law keeps
the uniform bounds with a threshold independent of the law.
-/

namespace SpinChain
open MeasureTheory FiniteField
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}

theorem expect_measurable (periodic : Bool) (β σ : ℝ) {p : Ω → Spin L → ℝ}
    (hp : ∀ x, Measurable (fun ω => p ω x)) (f : Spin L × Spin L → ℝ) :
    Measurable (fun ω => expect periodic β σ (p ω) f) := by
  let g (d : Ω × (Edge L → ℝ)) := pair (Covariance.law (p d.1) (energy periodic σ d.2) β) f
  have h : Measurable g := by
    have hp' (x : Spin L) : Measurable (fun d : Ω × (Edge L → ℝ) => p d.1 x) :=
      (hp x).comp measurable_fst
    unfold g pair Covariance.mean Covariance.base Covariance.law Covariance.norm Covariance.ray energy
    fun_prop
  simp only [expect_energy]
  exact (h.stronglyMeasurable.integral_prod_right' (ν := std (Edge L))).measurable

private theorem average {ν : Measure Ω} [IsProbabilityMeasure ν] {ε : ℝ}
    (he : 0 < ε) {f : Ω → ℝ} (hm : Measurable f)
    (h : ∀ᵐ ω ∂ν, 1 - min 1 (ε/2) < f ω ∧ f ω ≤ 1) :
    1 - ε < ∫ ω, f ω ∂ν ∧ (∫ ω, f ω ∂ν) ≤ 1 := by
  have hmin := min_le_left (1 : ℝ) (ε/2)
  have hi : Integrable f ν := .of_bound hm.aestronglyMeasurable 1 (by
    filter_upwards [h] with ω hω
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨by linarith [hω.1],hω.2⟩)
  have ha := integral_mono_ae (integrable_const (1 - min 1 (ε/2))) hi (h.mono fun _ hh => hh.1.le)
  have hb := integral_mono_ae hi (integrable_const (1 : ℝ)) (h.mono fun _ hh => hh.2)
  simp only [integral_const,probReal_univ,one_smul] at ha hb
  exact ⟨by linarith [min_le_right (1 : ℝ) (ε/2)],hb⟩

/-- The outer weights are averaged independently of all internal edges.
No size, moment or normalization restriction is needed for the partition
weights themselves, beyond almost sure positivity of their sum. -/
theorem order_independent {σ ε : ℝ} (hσ : 1/2 < σ) (hu : σ < 1) (he : 0 < ε) :
    ∃ B : ℝ, ∀ β ≥ B, ∀ (L : ℕ), 0 < L → ∀ (periodic : Bool),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
        (p : Ω → Spin L → ℝ), (∀ x, Measurable (fun ω => p ω x)) →
        (∀ᵐ ω ∂ν, (∀ x, 0 ≤ p ω x) ∧ ∑ x, p ω x ≠ 0) →
        let ab := ∫ ω, expect periodic β σ (p ω) (fun z => |overlap z|) ∂ν
        let sq := ∫ ω, expect periodic β σ (p ω) (fun z => overlap z ^ 2) ∂ν
        1 - ε < ab ∧ ab ≤ 1 ∧ 1 - ε < sq ∧ sq ≤ 1 := by
  obtain ⟨B,h⟩ := order_all (by linarith : 0 ≤ σ) hu (by positivity : 0 < min 1 (ε/2))
  refine ⟨B,?_⟩
  intro β hb L hL periodic Ω _ ν _ p hp hv
  have h₁ := average he (expect_measurable periodic β σ hp (fun z => |overlap z|)) (ν := ν)
    (hv.mono fun ω hh => by
      have ht := h β hb L hL periodic (p ω) hh.1 hh.2
      exact ⟨ht.1,ht.2.1⟩)
  have h₂ := average he (expect_measurable periodic β σ hp (fun z => overlap z ^ 2)) (ν := ν)
    (hv.mono fun ω hh => (h β hb L hL periodic (p ω) hh.1 hh.2).2.2)
  exact ⟨h₁.1,h₁.2,h₂⟩

end
end SpinChain

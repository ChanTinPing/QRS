module

public import QuantitativeChainScale
public import IndependentWeights
@[expose] public section

/-! # Quantitative Gaussian order with arbitrary independent priors -/

namespace QuantitativeChain
open MeasureTheory SpinChain ChainOrder GaussianFloor
noncomputable section

variable {β σ : ℝ} {L : ℕ}

theorem expectation_bounds (hL : 0 < L) (periodic : Bool) (p : Spin L → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0) :
    expect periodic β σ p (fun z => |overlap z|) ∈ Set.Icc (0:ℝ) 1 ∧
    expect periodic β σ p (fun z => overlap z ^ 2) ∈ Set.Icc (0:ℝ) 1 := by
  let : MeasurableSpace (Spin L) := ⊤
  let : MeasurableSingletonClass (Spin L) := ⟨fun _ => trivial⟩
  obtain ⟨ν, hν, htest⟩ := replica_law hp hn bond (amplitude periodic β σ)
  have he (f) : expect periodic β σ p f = ∫ z, f z ∂ν := (htest f).symm
  have h (z : Spin L × Spin L) : |overlap z| ≤ 1 :=
    mean_bound (X := site) (fun w i _ => abs_site w i) (Nat.zero_add L).le hL z
  rw [he,he]
  exact ⟨⟨integral_nonneg (fun _ => abs_nonneg _),
    (integral_mono Integrable.of_finite (integrable_const 1) h).trans_eq (by simp)⟩,
    ⟨integral_nonneg (fun _ => sq_nonneg _),
      (integral_mono Integrable.of_finite (integrable_const 1)
        (fun z => (sq_le_one_iff_abs_le_one _).mpr (h z))).trans_eq (by simp)⟩⟩

theorem deterministic (hb : 0 < β) (hσ : 0 ≤ σ) (hu : σ < 1) (hL : 0 < L)
    (periodic : Bool) (p : Spin L → ℝ) (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x ≠ 0) :
    1 - expect periodic β σ p (fun z => |overlap z|) ≤ series β σ ∧
    (max (1 - series β σ) 0)^2 ≤ expect periodic β σ p (fun z => overlap z ^ 2) := by
  let : MeasurableSpace (Spin L) := ⊤
  let : MeasurableSingletonClass (Spin L) := ⟨fun _ => trivial⟩
  obtain ⟨ν, hν, htest⟩ := replica_law hp hn bond (amplitude periodic β σ)
  have hpair : PairBound ν site β σ L := by
    intro a u z t h₁ h₂ hs hz
    rw [htest]
    exact rectangle LocalField.positive periodic hb hσ hp hn h₁ h₂ hs hz
  have hmeas (i : ℕ) (_ : i < L) : Measurable (fun w : Spin L × Spin L => site w i) :=
    measurable_of_countable _
  have hsite (w : Spin L × Spin L) (i : ℕ) (_ : i < L) := abs_site w i
  have he (f) : expect periodic β σ p f = ∫ z, f z ∂ν := (htest f).symm
  rw [he,he]
  have hd := interval hmeas hsite hpair hb hσ hu hL (Nat.zero_add L).le
  change (∫ z, 1 - |overlap z| ∂ν) ≤ _ at hd
  rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const,
    probReal_univ, one_smul] at hd
  refine ⟨hd,?_⟩
  let a := ∫ z, |overlap z| ∂ν
  have ha : max (1 - series β σ) 0 ≤ a :=
    max_le (by unfold a; linarith) (integral_nonneg (fun z => abs_nonneg _))
  refine (pow_le_pow_left₀ (le_max_right _ _) ha 2).trans ?_
  have h : (∫ z, 2*a*|overlap z| - a^2 ∂ν) ≤ ∫ z, overlap z ^ 2 ∂ν := by
    refine integral_mono Integrable.of_finite Integrable.of_finite (fun z => ?_)
    change 2*a*|overlap z| - a^2 ≤ overlap z^2
    nlinarith [sq_nonneg (|overlap z| - a), sq_abs (overlap z)]
  rw [integral_sub Integrable.of_finite (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at h
  unfold a at *
  linarith

theorem lower_average {S : Type*} [MeasurableSpace S] {ν : Measure S} [IsProbabilityMeasure ν]
    {f : S → ℝ} {a : ℝ} (hm : Measurable f)
    (h : ∀ᵐ x ∂ν, f x ∈ Set.Icc (0:ℝ) 1 ∧ a ≤ f x) :
    a ≤ ∫ x, f x ∂ν := by
  have hi : Integrable f ν := Integrable.of_bound hm.aestronglyMeasurable 1 (by
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1.1]; exact hx.1.2)
  exact le_trans (le_of_eq (by simp : a = ∫ _ : S, a ∂ν))
    (integral_mono_ae (integrable_const a) hi (h.mono fun _ hh => hh.2))

theorem independent (hb : 0 < β) (hσ : 0 ≤ σ) (hu : σ < 1) (hL : 0 < L)
    (periodic : Bool) {S : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (p : S → Spin L → ℝ) (hp : ∀ x, Measurable (fun ω => p ω x))
    (hv : ∀ᵐ ω ∂μ, (∀ x, 0 ≤ p ω x) ∧ ∑ x, p ω x ≠ 0) :
    1 - (∫ ω, expect periodic β σ (p ω) (fun z => |overlap z|) ∂μ) ≤ series β σ ∧
    (max (1 - series β σ) 0)^2 ≤
      ∫ ω, expect periodic β σ (p ω) (fun z => overlap z ^ 2) ∂μ := by
  constructor
  · rw [sub_le_comm]
    refine lower_average (expect_measurable periodic β σ hp (fun z => |overlap z|)) ?_
    filter_upwards [hv] with ω hω
    exact ⟨(expectation_bounds hL periodic (p ω) hω.1 hω.2).1,
      sub_le_comm.mp (deterministic hb hσ hu hL periodic (p ω) hω.1 hω.2).1⟩
  · refine lower_average (expect_measurable periodic β σ hp (fun z => overlap z ^ 2)) ?_
    filter_upwards [hv] with ω hω
    exact ⟨(expectation_bounds hL periodic (p ω) hω.1 hω.2).2,
      (deterministic hb hσ hu hL periodic (p ω) hω.1 hω.2).2⟩

end
end QuantitativeChain

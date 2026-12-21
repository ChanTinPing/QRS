module

public import FVFlexibleStep
public import FVRateLoss
@[expose] public section

/-! # Arbitrary block lengths and the original power-law grid

For x = (N^σ/β)^(1/(1-ε)) the choice r = N x^(-h) produces three
smaller terms. The precise exponents occur in `power`. No moment
beyond the second is required. The law supplies τ and C through
`FVCompare.crossing`.
-/

namespace FVFlexible
open Real MeasureTheory ChainOrder Scales SpinChain FiniteField
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {L s n : ℕ}
  {β σ τ C x r ε h N : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ]

/-- Bound on the actual chain for independent prior weights. -/
theorem estimate (per : Bool) {p : Ω → Spin L → ℝ}
    (hp : ∀ x, Measurable (fun ω => p ω x))
    (hv : ∀ᵐ ω ∂κ, (∀ x, 0 ≤ p ω x) ∧ ∑ x, p ω x ≠ 0)
    (hc : FVCompare.Crossing ν τ C) (hs : 0 ≤ σ)
    (ht : 0 < τ) (hC : 0 < C) (hb : 0 < β) (hn : 0 < n) (he : s+n ≤ L)
    (hx₁ : 1 ≤ x) (hxn : x ≤ n) (hr : 0 < r) :
    (∫ ω, ∫ g, pair (Covariance.law (p ω) (energy per σ g) β)
      (fun z => splitLoss x s n (site z)) ∂Measure.pi (fun _ : Edge L => ν) ∂κ) ≤
      √(2 * (error β σ τ C x r n + 16 * ((r+x)/n))) := by
  refine FVRateLoss.independent hp hv (fun _ => by unfold energy; fun_prop) ?_
  intro w h₁ h₂
  let : MeasurableSpace (Spin L) := ⊤
  let : MeasurableSingletonClass (Spin L) := ⟨fun _ => trivial⟩
  obtain ⟨ρ, hρ, htest⟩ := FVOrder.replicas ν per β σ h₁ h₂
  have hpair : FVStep.Pairs ρ site β σ τ C L := by
    intro s n a m z k r he' ha haz hz hm' hk hr' hl' hu'
    rw [htest]
    exact FVRectangle.rectangle per hb hs hc h₁ h₂ he' ha haz hz hm' hk hr' hl' hu'
  refine (htest (fun z => splitLoss x s n (site z))).symm.trans_le ?_
  exact step hpair (fun z i _ => abs_site z i) hb ht hC hn he hx₁ hxn hr
    (le_add_of_nonneg_left hr.le) (le_add_of_nonneg_right (by linarith))

def target (N β σ ε : ℝ) := (N^σ / β)^(1/(1-ε))

theorem parameters (hn : 0 < N) (hb : 1 ≤ β) (hs : 0 < σ) (he : ε < 1)
    (hx : x = target N β σ ε) :
    β * N^(-σ) = x^(ε-1) ∧ x^((1-ε)/σ) ≤ N := by
  have hb' : 0 < β := by linarith
  have he' : 0 < 1 - ε := by linarith
  have heq : x^(1-ε) = N^σ / β := by
    rw [hx, target, ← rpow_mul (by positivity), one_div, inv_mul_cancel₀ he'.ne', rpow_one]
  constructor
  · rw [show ε-1 = -(1-ε) by ring, rpow_neg hn.le,
      rpow_neg (show 0 ≤ x by rw [hx,target]; positivity), heq, inv_div, div_eq_mul_inv]
  · rw [div_eq_mul_inv, rpow_mul (show 0 ≤ x by rw [hx,target]; positivity), heq]
    have h := rpow_le_rpow (by positivity : 0 ≤ N^σ/β)
      (div_le_self (by positivity) hb) (inv_nonneg.mpr hs.le)
    rwa [← rpow_mul hn.le, mul_inv_cancel₀ hs.ne', rpow_one] at h

theorem power_eq (hn : 0 < N) (hx : 0 < x) (hb : β * N^(-σ) = x^(ε-1)) :
    error β σ τ C x (N * x^(-h)) N + 16 * ((N * x^(-h)+x)/N) =
      D (τ * x^ε / 4) + 4*C * x^(3*ε-1+3*σ*h) + 16 * (x^(-h) + x/N) := by
  have hd : τ * (β * N^(-σ)) * (x/4) = τ * x^ε / 4 := by
    rw [hb, rpow_sub hx, rpow_one]
    field_simp
  have he : 4*C*x^2 * (β * (N*x^(-h))^(-σ))^3 = 4*C * x^(3*ε-1+3*σ*h) := by
    rw [mul_rpow hn.le (by positivity), ← mul_assoc β, hb, ← rpow_mul hx.le,
      ← rpow_add hx, ← rpow_mul_natCast hx.le]
    rw [show 3*ε-1+3*σ*h = 2 + (ε - 1 + -h * -σ) * (↑(3:ℕ):ℝ) by push_cast; ring,
      rpow_add hx, rpow_two, mul_assoc (4*C)]
  rw [error, hd, he, add_div, mul_div_cancel_left₀ _ hn.ne']

/-- The exact power errors for the older, freely chosen parameters.
Here 1/γ = (1-ε)/σ. The third error counts the endpoints of near pairs. -/
theorem power (per : Bool) {p : Ω → Spin L → ℝ}
    (hp : ∀ x, Measurable (fun ω => p ω x))
    (hv : ∀ᵐ ω ∂κ, (∀ x, 0 ≤ p ω x) ∧ ∑ x, p ω x ≠ 0)
    (hc : FVCompare.Crossing ν τ C) (hs : 0 < σ)
    (ht : 0 < τ) (hC : 0 < C) (hb : 1 ≤ β) (hn : 0 < n) (he : s+n ≤ L)
    (he' : ε < 1-σ) (hx : x = target n β σ ε) (hx₁ : 1 ≤ x) (h : ℝ) :
    (∫ ω, ∫ g, pair (Covariance.law (p ω) (energy per σ g) β)
      (fun z => splitLoss x s n (site z)) ∂Measure.pi (fun _ : Edge L => ν) ∂κ) ≤
    √(2 * (D (τ * x^ε / 4) + 4*C * x^(3*ε-1+3*σ*h) +
      16 * (x^(-h) + x^(1-(1-ε)/σ)))) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hx' : 0 < x := by linarith
  obtain ⟨hb',hu⟩ := parameters hn' hb hs (by linarith : ε < 1) hx
  have hxn : x ≤ n := by
    refine le_trans ?_ hu
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx₁
      (show 1 ≤ (1-ε)/σ from (one_le_div hs).mpr (by linarith))
  have hi : x / n ≤ x^(1-(1-ε)/σ) := by
    rw [rpow_sub hx', rpow_one]
    exact div_le_div_of_nonneg_left hx'.le (by positivity) hu
  have he'' := estimate per hp hv hc hs.le ht hC (by linarith : 0 < β) hn he hx₁ hxn
    (by positivity : 0 < (n:ℝ)*x^(-h))
  rw [power_eq hn' hx' hb'] at he''
  exact he''.trans (sqrt_le_sqrt (by linarith))

/-- Collapse the three powers to any common decay exponent η and give
the logarithmic estimate at an explicit threshold. -/
theorem power_cap {η : ℝ} (ht : 0 < τ) (hC : 0 < C) (hx : 0 < x) (hε : 0 < ε)
    (hη : 0 < η) (ha : η ≤ 1-3*ε-3*σ*h) (hb : η ≤ h) (hc : η ≤ (1-ε)/σ-1)
    (hl : 1 ≤ log x) (hlog : 32 ≤ ε/2 * log x) (hf : -log (τ/4) ≤ ε/2 * log x) :
    √(2 * (D (τ * x^ε / 4) + 4*C * x^(3*ε-1+3*σ*h) +
      16 * (x^(-h) + x^(1-(1-ε)/σ)))) ≤
      √(2 * (D (τ * x^ε / 4) + (4*C+32) * x^(-η))) ∧
    √(2 * (D (τ * x^ε / 4) + (4*C+32) * x^(-η))) ≤
      √(2 * (25 / √(ε/2) + (4*C+32)/η)) / √(√(log x)) := by
  have hx₁ : 1 ≤ x := (one_le_exp (show 0 ≤ log x by linarith)).trans_eq (exp_log hx)
  constructor
  · have h₁ := rpow_le_rpow_of_exponent_le hx₁ (show 3*ε-1+3*σ*h ≤ -η by linarith)
    have h₂ := rpow_le_rpow_of_exponent_le hx₁ (neg_le_neg hb)
    have h₃ := rpow_le_rpow_of_exponent_le hx₁ (show 1-(1-ε)/σ ≤ -η by linarith)
    exact sqrt_le_sqrt (by linarith only [mul_le_mul_of_nonneg_left h₁ hC.le,h₂,h₃])
  have hp : 0 < log x := by linarith
  have hi : ε/2 * log x ≤ log (τ * x^ε / 4) := by
    rw [show τ * x^ε / 4 = τ/4 * x^ε by ring, log_mul (by positivity) (by positivity),
      log_rpow hx]
    linarith
  have hd : D (τ * x^ε / 4) ≤ 25 / √(ε/2) / √(log x) := by
    rw [div_div, ← sqrt_mul (by positivity)]
    exact (D_tail (hlog.trans hi)).trans (div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (sqrt_le_sqrt hi))
  have he : x^(-η) ≤ 1 / (η * √(log x)) := by
    rw [rpow_neg hx.le, ← one_div, rpow_def_of_pos hx]
    apply one_div_le_one_div_of_le (by positivity)
    have hu : √(log x) ≤ log x := sqrt_le_iff.mpr ⟨hp.le, by nlinarith⟩
    linarith only [add_one_le_exp (log x * η), mul_le_mul_of_nonneg_left hu hη.le]
  rw [← sqrt_div (by positivity : 0 ≤ 2 * (25 / √(ε/2) + (4*C+32)/η)),
    mul_div_assoc (2:ℝ) (25 / √(ε/2) + (4*C+32)/η), add_div (25 / √(ε/2)) ((4*C+32)/η)]
  apply sqrt_le_sqrt
  have hh := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*C+32)
  rw [← mul_div_assoc, mul_one, ← div_div] at hh
  linarith only [hh,hd]

end
end FVFlexible

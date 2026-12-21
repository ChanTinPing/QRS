module

public import ZigzagPoissonSaddle
public import ZigzagSparseFactor
public import Response.Zigzag.Model
@[expose] public section

/-! Combining the high-side top-class extraction factor with the
centered Poisson bound. The input exponential error can include the
residual cell sum and the local random tag field. -/
open Finset Filter Real
open scoped Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

def topPoissonMean (x k b : ℕ) : ℝ :=
  (k:ℝ)^2 * ((b.factorial:ℝ)*2^(b.choose 2)) / (x.descFactorial b:ℝ)

def topCoincidenceFactor (x k b j : ℕ) : ℝ :=
  (k.descFactorial j:ℝ)^2 * ((b.factorial:ℝ)*2^(b.choose 2))^j /
    ((j.factorial:ℝ) * (x.descFactorial (b*j):ℝ))

theorem topPoissonMean_expected (x k b : ℕ) : topPoissonMean x k b = (k:ℝ)^2 / expected x b := by
  unfold topPoissonMean expected
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, div_div_eq_mul_div]
  field_simp

/-- Equation (8) expressed as a Poisson mass times its finite sampling
correction and the compensating exponential. -/
theorem topCoincidenceFactor_poisson {x k b j : ℕ} (hx : 0 < x) (hk : 0 < k)
    (hxj : b*j ≤ x) (hxb : b ≤ x) (hkj : j ≤ k) :
    exp (-topPoissonMean x k b) * topCoincidenceFactor x k b j =
      poissonMass (topPoissonMean x k b) j * exp (topFactorialCorrection x k b j) := by
  have pos : 0 < (x.descFactorial b:ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hxb
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [topFactorialCorrection_exact hx hk hxj hxb hkj]
  unfold topCoincidenceFactor poissonMass topPoissonMean
  rw [div_pow, mul_pow ((k:ℝ)^2), ← pow_mul, mul_comm 2 j, pow_mul]
  simp only [div_pow]
  field_simp [pos.ne',hk'.ne']

def topExtractionError (x k b j : ℕ) : ℝ :=
  4*(j:ℝ)^3/(k:ℝ)^2 + 2*j*(b:ℝ)^3/(x:ℝ)^2 + 2*((b*j:ℕ):ℝ)^3/(x:ℝ)^2 +
    (j:ℝ)/k + j*(b:ℝ)^2/(2*x)

theorem topExtractionError_mono {x k b j J : ℕ} (h : j ≤ J) :
    topExtractionError x k b j ≤ topExtractionError x k b J := by
  unfold topExtractionError
  push_cast
  gcongr

def topQuadratic (x k b : ℕ) : ℝ := (b:ℝ)^2/(2*x)-1/k

def topTilt (x k b : ℕ) : ℝ := topPoissonMean x k b/k

def topPairExponent (x k b j : ℕ) : ℝ :=
  let S := topPoissonMean x k b
  let β := topTilt x k b
  2*β*j - S - β*S - (b:ℝ)^2*S^2/(2*x)

/-- The high-side sparse envelope of (10) after summing over the
extracted common top classes. The stated error is uniform across `A`. -/
theorem sparse_top_extraction_window {x k b J : ℕ → ℕ} {err : ℕ → ℝ} {A : ℕ → Finset ℕ}
    (size : ∀ᶠ i in atTop, 0 < x i ∧ 0 < k i ∧ 2*b i ≤ x i ∧
      ∀ j ∈ A i, j ≤ J i ∧ 2*j ≤ k i ∧ 2*(b i*j) ≤ x i ∧
        (j:ℝ) ≤ 10*topPoissonMean (x i) (k i) (b i))
    (rate : Tendsto (fun i => saddleRate (topPoissonMean (x i) (k i) (b i))
      (topTilt (x i) (k i) (b i)) (topQuadratic (x i) (k i) (b i))) atTop (𝓝 0))
    (var : Tendsto (fun i => topPoissonMean (x i) (k i) (b i) *
      (saddleRate (topPoissonMean (x i) (k i) (b i)) (topTilt (x i) (k i) (b i))
        (topQuadratic (x i) (k i) (b i)))^2) atTop (𝓝 0))
    (fall : Tendsto (fun i => topExtractionError (x i) (k i) (b i) (J i)) atTop (𝓝 0))
    (error : Tendsto err atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop,
      ∑ j ∈ A i, topCoincidenceFactor (x i) (k i) (b i) j *
        exp (topPairExponent (x i) (k i) (b i) j + err i) ≤ 1+ε := by
  let S i := topPoissonMean (x i) (k i) (b i)
  let β i := topTilt (x i) (k i) (b i)
  let C i := topQuadratic (x i) (k i) (b i)
  let e i := topExtractionError (x i) (k i) (b i) (J i)
  have nn i : 0 ≤ S i := by unfold S topPoissonMean; positivity
  have cap : ∀ᶠ i in atTop, ∀ j ∈ A i, (j:ℝ) ≤ 10*S i := size.mono fun _ h _ hj => (h.2.2.2 _ hj).2.2.2
  have ee : Tendsto (fun i => err i + e i) atTop (𝓝 0) := by simpa only [add_zero] using error.add fall
  have saddle := sparse_poisson_window (Eventually.of_forall nn) cap rate var ee hε
  filter_upwards [size,saddle] with i hi hsum
  refine (sum_le_sum fun j hj => ?_).trans hsum
  obtain ⟨hx,hk,hb,limits⟩ := hi
  obtain ⟨hJ,hkj,hxj,hcap⟩ := limits j hj
  have factor := topCoincidenceFactor_poisson hx hk (by omega : b i*j ≤ x i)
    (by omega : b i ≤ x i) (by omega : j ≤ k i)
  have eqβ : β i * S i = (S i)^2/k i := by unfold β topTilt S; ring
  have exp_eq := saddleExponent_paper (b i) eqβ (rfl : C i = (b i:ℝ)^2/(2*x i)-1/k i) j
  have approx := ((le_abs_self _).trans (topFactorialCorrection_error hx hk hxj hb hkj)).trans
    (topExtractionError_mono (x:=x i) (k:=k i) (b:=b i) hJ)
  change topFactorialCorrection (x i) (k i) (b i) j - C i*(j:ℝ)^2 ≤ e i at approx
  have exp_split : topPairExponent (x i) (k i) (b i) j + err i =
      -(S i) + (saddleExponent (S i) (β i) (C i) j - C i*(j:ℝ)^2 + err i) := by
    unfold topPairExponent
    rw [exp_eq]
    change 2*(β i)*j-(S i)-(β i)*(S i)-(b i:ℝ)^2*(S i)^2/(2*x i)+err i = _
    ring
  rw [exp_split, exp_add, ← mul_assoc, mul_comm (topCoincidenceFactor _ _ _ _), factor,
    mul_assoc, ← exp_add]
  have pm : 0 ≤ poissonMass (S i) j := by unfold poissonMass; positivity [nn i]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) pm
  change topFactorialCorrection (x i) (k i) (b i) j +
    (saddleExponent (S i) (β i) (C i) j-C i*(j:ℝ)^2+err i) ≤
      saddleExponent (S i) (β i) (C i) j + (err i+e i)
  linarith

end Response.Zigzag.Replica.FibreRepair

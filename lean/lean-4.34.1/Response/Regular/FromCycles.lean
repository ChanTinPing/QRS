module

public import Response.Regular.Factorial
public import Response.Regular.Trace
@[expose] public section

open Real Filter SimpleGraph
noncomputable section
namespace Response.Regular

theorem rate_lower {D : ℝ} (hd : 2 ≤ D) (n : ℕ) : 1 ≤ cycleRate D n := by
  unfold cycleRate
  rw [one_le_div (by positivity)]
  induction n with
  | zero => simp; exact hd
  | succ n ih =>
    rw [pow_succ D (n+1),Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ D^(n+1) by
      have : 0 ≤ D := by linarith
      positivity)]

theorem uniform_floor {r a : ℕ → ℝ} (hr : ∀ j, 1 ≤ r j) (ha : ∀ j, 0 < a j)
    {V : ℝ} (sum : HasSum (fun j => r j * (a j-1)^2) V) :
    ∃ κ > 0, ∀ i, κ ≤ a i := by
  have tail := sum.summable.tendsto_atTop_zero
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tail.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)))
  have first (n : ℕ) : ∃ k > 0, ∀ i < n, k ≤ a i := by
    induction n with
    | zero => exact ⟨1,one_pos,by simp⟩
    | succ n ih =>
      obtain ⟨k,hk,hkn⟩ := ih
      refine ⟨min k (a n),lt_min hk (ha _),fun i hi => ?_⟩
      rcases (Nat.lt_succ_iff.mp hi).lt_or_eq with h | rfl
      · exact (min_le_left _ _).trans (hkn _ h)
      · exact min_le_right _ _
  obtain ⟨k,hk,hkn⟩ := first N
  refine ⟨min k (1/2),lt_min hk (by norm_num),fun i => ?_⟩
  by_cases h : i < N
  · exact (min_le_left _ _).trans (hkn _ h)
  refine (min_le_right _ _).trans ?_
  have hi : r i * (a i - 1)^2 < 1/4 := hN i (Nat.le_of_not_lt h)
  have hh := mul_le_mul_of_nonneg_right (hr i) (sq_nonneg (a i-1))
  nlinarith

variable {I : Type*} [Fintype I]

/-- Concrete input theorem using the one-replica nonconstant spectrum
and the cycle exclusions. The weight is normalized on the simple law. -/
theorem from_cycles (d k : ℕ) {D : ℝ} (hd : 2 ≤ D) (x : I → ℝ)
    (spec : ∀ i j, |D*x i*x j| < 1) (b : ℕ → ℝ) {A B P : ℝ}
    (hp : 0 < P) (ha : HasSum (fun i => cycleRate D i * b i) A)
    (hb : HasSum (fun i => cycleRate D i * (2*(1+traceExcess x i)*b i-b i^2)) B)
    (cycle : ∀ i : ℕ, 0 < 1 + traceExcess x (i+2) - b (i+2))
    (Y : (n : ℕ) → SimpleGraph (Fin n) → ℝ)
    (X : (m n : ℕ) → SimpleGraph (Fin n) → Fin m → ℕ)
    (pos : ∀ n G, 0 ≤ Y n G)
    (sound : ∀ n G, G ∈ sample d n → Y n G ≠ 0 →
      ∃ M : Fin n → Fin n → Option (Fin k), Valid G M ∧ (residual G M).IsAcyclic) :
    let u := fun j => 1 + traceExcess x j - b j
    let S := Finset.range 2
    let p₀ := exp (-(∑ j ∈ S, cycleRate D j))
    let c₁ := (√P)⁻¹ * exp (-A) * exp (-(∑ j ∈ S, cycleRate D j*u j))
    let c₂ := (√(P^2*pairDet D x))⁻¹ * exp (-B) * exp (-(∑ j ∈ S, cycleRate D j*u j^2))
    (∀ m, FactorialLimits (uniform d) (X m)
      (fun i => cycleRate D (i.val+2)) (admissible d)) →
    (∀ m, FactorialLimits (fun n G => uniform d n G * Y n G) (X m)
      (fun i => cycleRate D (i.val+2) * u (i.val+2)) (admissible d)) →
    (∀ z > c₂*p₀/c₁^2, ∀ᶠ n in admissible d, second (uniform d n) (Y n) < z) →
    Tendsto (cdf d k) (admissible d) (nhds 1) := by
  intro u S p₀ c₁ c₂ base bias upper
  have sum := remaining_series D x spec b ha hb
  obtain ⟨κ,hκ,lb⟩ := uniform_floor (r := fun i => cycleRate D (i+2))
    (a := fun i => u (i+2)) (fun i => rate_lower hd _) cycle sum
  refine regular_lower_of_factorials d k Y X pos sound
    (fun i => zero_le_one.trans (rate_lower hd _)) hκ lb sum base bias ?_
  have eq : c₂*p₀/c₁^2 = exp (simpleExponent D x b A B) := simple_ratio D x spec hp b A B
  rw [← eq]
  exact upper

end Response.Regular

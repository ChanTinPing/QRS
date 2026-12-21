module

public import Response.SATSign.FaceHighLaw
@[expose] public section

/-!
# Tagged projection: exact, finite square tail

Only rows 0,...,J+3 enter. For J=168 these are rows 0,...,171.
No summation in the warning order is exchanged with a limit.
-/
noncomputable section
namespace Response.SATSign.Tagged
open Finset Set MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem row_midpoint (A a : α → ℝ) (hA : ∀ᵐ u ∂μ, A u ∈ Icc (0:ℝ) 1)
    (ha : ∀ᵐ u ∂μ, a u ∈ Icc (0:ℝ) 1)
    (hI : ∀ j t : ℕ, Integrable (fun u => A u * (1-A u)^j * (1-a u)^t) μ)
    (j t : ℕ) :
    2 * highWarningRow μ A a (j+1) t ≤
      highWarningRow μ A a j t + highWarningRow μ A a (j+2) t := by
  unfold highWarningRow
  rw [← integral_const_mul, ← integral_add (hI j t) (hI (j+2) t)]
  apply integral_mono_ae ((hI (j+1) t).const_mul 2) ((hI j t).add (hI (j+2) t))
  filter_upwards [hA,ha] with u hu hv
  simp only [Pi.add_apply]
  have hw := mul_nonneg (mul_nonneg (mul_nonneg hu.1
    (pow_nonneg (sub_nonneg.2 hu.2) j)) (pow_nonneg (sub_nonneg.2 hv.2) t)) (sq_nonneg (A u))
  rw [pow_succ _ (j+1), pow_succ _ j]
  linarith only [hw]

/-- At each truncation keep the *last* half cross term in the induction.
The endpoint thus uses just the available adjacent pairs. -/
theorem finite_tail (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hc : ∀ j, 2*x (j+1) ≤ x j + x (j+2)) (J : ℕ) :
    x 2 * x 3 / 2 + (∑ j ∈ range J, (x (j+3))^2) +
      x (J+2)*x (J+3)/2 ≤
    ∑ j ∈ range (J+1), x (j+2) * x (j+3) := by
  induction J with
  | zero =>
    simp only [sum_range_one, sum_range_zero, zero_add, add_zero]
    exact le_of_eq (by ring)
  | succ J ih =>
    rw [sum_range_succ _ J, sum_range_succ _ (J+1)]
    have hm := mul_le_mul_of_nonneg_left (hc (J+2)) (hx (J+3))
    linarith only [hm,ih]

theorem finite_budget (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hc : ∀ j, 2*x (j+1) ≤ x j + x (j+2)) (J : ℕ) :
    x 0*x 1 + x 1*x 2 + x 2*x 3/2 + (∑ j ∈ range J, (x (j+3))^2) ≤
      x 0*x 1 + ∑ j ∈ range (J+2), x (j+1) * x (j+2) := by
  have hf := finite_tail x hx hc J
  have hn := mul_nonneg (hx (J+2)) (hx (J+3))
  rw [sum_range_succ' _ (J+1)]
  simp only [zero_add]
  linarith only [hf,hn]

/-- The right-hand side is the actual pair budget used by FaceHighLaw. -/
theorem integrated_budget [IsProbabilityMeasure μ]
    (A a : α → ℝ) (hA : ∀ᵐ u ∂μ, A u ∈ Icc (0:ℝ) 1)
    (ha : ∀ᵐ u ∂μ, a u ∈ Ioc (0:ℝ) 1)
    (hI : ∀ j t : ℕ, Integrable (fun u => A u * (1-A u)^j * (1-a u)^t) μ)
    (hB : Integrable (fun u : α × α =>
      highWarning_pairBudget (A u.1) (A u.2) (a u.1) (a u.2)) (μ.prod μ))
    (J N : ℕ) :
    let x := highWarningRow μ A a
    (∑ t ∈ range N, (x 0 t*x 1 t + x 1 t*x 2 t + x 2 t*x 3 t/2 +
       (∑ j ∈ range J, (x (j+3) t)^2))) ≤
      ∫ u : α × α, highWarning_pairBudget (A u.1) (A u.2) (a u.1) (a u.2) ∂μ.prod μ := by
  have ha' : ∀ᵐ u ∂μ, a u ∈ Icc (0:ℝ) 1 :=
    ha.mono fun _ h => ⟨h.1.le,h.2⟩
  have hn := (highWarningRow_order A a hA ha' hI).1
  refine le_trans ?_ (highWarning_budget_rows A a hA ha hI hB (J+1) N)
  apply sum_le_sum
  intro t _
  exact finite_budget (fun j => highWarningRow μ A a j t)
    (fun j => hn j t) (fun j => row_midpoint A a hA ha' hI j t) J

#print axioms integrated_budget
end Response.SATSign.Tagged

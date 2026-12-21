module

public import Response.Regular.Sparse
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

theorem upper_cost {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    cost x y * y ≤ (x-y)^2 := by
  unfold cost
  rcases hx.eq_or_lt with z|h
  · rw [← z]; simp [sq]
  have b := log_le_sub_one_of_pos (div_pos h hy)
  field_simp at b
  linarith only [mul_le_mul_of_nonneg_left b hx]

theorem log_large {w z : ℝ} (hz : 0 < z) (hw : 16*z ≤ w) : 2 ≤ log (w/z) := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  have aux : log ((2:ℝ)^4) ≤ log (w/z) := log_le_log (show (0:ℝ) < 2^4 by norm_num)
    ((le_div_iff₀ hz).mpr (by norm_num; linarith))
  rw [log_pow] at aux
  norm_num at h aux
  linarith

/-- Entropy transfer between the centre and port laws. A small displacement
of the deviation costs a quadratic term, also at the boundary x=0 or w=0. -/
theorem shift_cost {x y w z : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hw : 0 ≤ w) (hz : 0 < z)
    (h₁ : y ≤ 2*z) (h₂ : z ≤ 2*y) :
    cost x y ≤ 272*cost w z + 4*((x-y)-(w-z))^2/y := by
  have h := upper_cost hx hy
  have p := cost_nonneg hw hz
  have s := sq_nonneg ((x-y)-(w-z))
  by_cases ne : (x-y)^2 ≤ 4*((x-y)-(w-z))^2
  · exact (le_div_iff₀ hy |>.mpr (h.trans ne)).trans
      (le_add_of_nonneg_left (by positivity))
  have mid : (x-y)^2 ≤ 4*(w-z)^2 := by
    nlinarith [sq_nonneg ((x-y)-2*(w-z))]
  have shift : x-y ≤ 2*w := by
    nlinarith [sq_nonneg ((x-y)-2*(w-z))]
  apply le_add_of_le_of_nonneg _ (by positivity)
  by_cases small : w ≤ 16*z
  · apply le_of_mul_le_mul_right _ hy
    have d := local_cost hw hz
    nlinarith [mul_le_mul_of_nonneg_right h₂ p, mul_le_mul_of_nonneg_right small p]
  have big := log_large hz (le_of_not_ge small)
  have c : w * log (w/z) ≤ 2 * cost w z := by
    unfold cost; nlinarith [mul_le_mul_of_nonneg_left big hw]
  have huge : w ≤ cost w z := by nlinarith [mul_le_mul_of_nonneg_left big hw]
  by_cases xy : x ≤ y
  · apply le_of_mul_le_mul_right _ hy
    nlinarith
  have x0 : 0 < x := by linarith
  have bound : x/y ≤ (w/z)^2 := by
    have t : x ≤ 3*w := by linarith
    field_simp
    have hzw : z^2 * 3 ≤ w*y := by
      nlinarith [mul_le_mul_of_nonneg_right h₂ hw]
    nlinarith [mul_le_mul_of_nonneg_left hzw hw,
      mul_le_mul_of_nonneg_right t (sq_nonneg z)]
  have logb := log_le_log (div_pos x0 hy) bound
  rw [log_pow] at logb
  norm_num at logb
  have t : x ≤ 3*w := by linarith
  unfold cost at *
  nlinarith [mul_le_mul_of_nonneg_left logb hx,
    mul_le_mul_of_nonneg_right t (show 0 ≤ log (w/z) by linarith)]


variable {B Ω : Type*} [Fintype Ω] [Fintype B]

/-- Finite quantitative version of the centre-to-port comparison in
Warning II §2. The discrepancy test can use a different weight in each cell. -/
theorem centre_transfer (p q : Ω → ℝ) (F W : B → Ω → ℝ) (s : Ω → Finset B)
    (r μ r₀ μ₀ : B → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hw : ∀ b x, 0 ≤ W b x) (dom : ∀ b x, (p x-q x)^2 ≤ W b x * cost (p x) (q x))
    (supp : ∀ b x, b ∉ s x → F b x = 0)
    {R : ℝ} (hr : 0 ≤ R) (bound : ∀ b, ∑ x, W b x * F b x ^ 2 ≤ R)
    {k : ℕ} (size : ∀ x, (s x).card ≤ k)
    {v : ℝ} (hv : 0 < v) (base : ∀ b, v ≤ μ b)
    (pos : ∀ b, 0 ≤ r b) (pos₀ : ∀ b, 0 ≤ r₀ b)
    (one : ∀ b, μ b ≤ 2*μ₀ b) (two : ∀ b, μ₀ b ≤ 2*μ b)
    (eq : ∀ b, r b - μ b - (r₀ b - μ₀ b) = ∑ x, (p x-q x)*F b x) :
    (∑ b, cost (r b) (μ b)) ≤ 272 * (∑ b, cost (r₀ b) (μ₀ b)) +
      4/v * (R * (k * ∑ x, cost (p x) (q x))) := by
  have sq := sparse_test p q F W s hp hq hw dom supp hr bound size
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left sq
    (show 0 ≤ 4/v by positivity)))
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro b _
  have hy := hv.trans_le (base b)
  have hy₀ : 0 < μ₀ b := by linarith [one b]
  refine (shift_cost (pos b) hy (pos₀ b) hy₀ (one b) (two b)).trans ?_
  rw [eq b,div_mul_eq_mul_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hv (base b))

end Response.Regular

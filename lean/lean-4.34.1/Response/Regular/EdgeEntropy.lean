module

public import Response.Regular.RootTransfer
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

theorem product_cost {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 < u) (hv : 0 < v) :
    cost (x*y) (u*v) = y*cost x u + x*cost y v + (x-u)*(y-v) := by
  unfold cost
  rcases hx.eq_or_lt with e|xp
  · rw [← e]; ring
  rcases hy.eq_or_lt with e|yp
  · rw [← e]; ring
  rw [← div_mul_div_comm,log_mul (by positivity) (by positivity)]
  ring

theorem scale_cost {x u k : ℝ} (hk : 0 ≤ k) :
    cost (k*x) (k*u) = k*cost x u := by
  rcases hk.eq_or_lt with e|p
  · simp [← e,cost]
  unfold cost
  rw [mul_div_mul_left _ _ p.ne']
  ring

theorem planted_cap {x y L : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (hl : 1 ≤ L)
    (supp : 0 < x → exp (-L) ≤ y) : log (x/y) ≤ L := by
  rcases hx.eq_or_lt with z|p
  · rw [← z,zero_div,log_zero]; linarith
  have py := (exp_pos _).trans_le (supp p)
  rw [log_le_iff_le_exp (div_pos p py),div_le_iff₀ py]
  have h := mul_le_mul_of_nonneg_left (supp p) (exp_pos L).le
  rw [← exp_add,add_neg_cancel,exp_zero] at h
  exact hu.trans h

variable {B : Type*} [Fintype B]

theorem product_total {r μ : B → ℝ} (hr : ∀ a, 0 ≤ r a) (hm : ∀ a, 0 < μ a)
    (nr : ∑ a, r a = 1) (nm : ∑ a, μ a = 1) :
    (∑ a, ∑ b, cost (r a*r b) (μ a*μ b)) = 2*∑ a, cost (r a) (μ a) := by
  simp_rw [product_cost (hr _) (hr _) (hm _) (hm _)]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib,nr,nm,one_mul,sub_self,mul_zero,add_zero]
  ring

/-- The information bound needed before Warning II (3), including
forbidden pairs and zero actual port masses. -/
theorem edge_entropy {r μ : B → ℝ} (hr : ∀ a, 0 ≤ r a) (hm : ∀ a, 0 < μ a)
    (nr : ∑ a, r a = 1) (nm : ∑ a, μ a = 1)
    (H K : B → B → ℝ) {U L : ℝ} (hl : 1 ≤ L)
    (hx : ∀ a b, 0 ≤ H a b)
    (hk : ∀ a b, 0 ≤ K a b) (hu : ∀ a b, K a b ≤ U)
    (support : ∀ a b, K a b = 0 → H a b = 0)
    (cap : ∀ a b, log (H a b / (K a b*(μ a*μ b))) ≤ L) :
    (∑ a, ∑ b, cost (H a b) (K a b*(μ a*μ b))) ≤
    520*U*(∑ a, cost (r a) (μ a)) +
      260*L*(∑ a, ∑ b, (√(H a b)-√(K a b*(r a*r b)))^2) := by
  have point (a b) : cost (H a b) (K a b*(μ a*μ b)) ≤
      260*U*cost (r a*r b) (μ a*μ b) +
      260*L*(√(H a b)-√(K a b*(r a*r b)))^2 := by
    have h := mul_le_mul_of_nonneg_right (hu a b)
      (cost_nonneg (mul_nonneg (hr a) (hr b)) (mul_pos (hm a) (hm b)))
    rcases (hk a b).eq_or_lt with z|p
    · rw [support a b z.symm,← z,zero_mul,zero_mul]
      rw [← z,zero_mul] at h
      simp only [cost,zero_mul,sub_zero,add_zero,sqrt_zero,ne_eq,OfNat.ofNat_ne_zero,
        not_false_eq_true,zero_pow,mul_zero]
      unfold cost at h
      linarith only [h]
    have u := root_transfer (hx a b) (mul_nonneg p.le (mul_nonneg (hr a) (hr b)))
      (mul_pos p (mul_pos (hm a) (hm b))) hl (cap a b)
    rw [scale_cost p.le] at u
    linarith only [u,h]
  have h := Finset.sum_le_sum (s:=Finset.univ) fun a _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun b _ => point a b
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,product_total hr hm nr nm] at h
  linarith only [h]

end Response.Regular

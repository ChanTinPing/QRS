module

public import Response.Regular.Band
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

theorem ratio_control {y u : ℝ} (hy : 0 < y) (hu : 0 ≤ u) (small : u ≤ 1/2)
    (h : |log y| ≤ u) : |y-1| ≤ 2*u := by
  obtain ⟨l,r⟩ := abs_le.mp h
  have a := (one_sub_inv_le_log_of_pos hy).trans r
  have b : y-1 ≤ y*u := by
    have h := mul_le_mul_of_nonneg_left a hy.le
    rw [mul_sub,mul_one,mul_inv_cancel₀ hy.ne'] at h
    exact h
  have c : y ≤ 2 := by nlinarith
  exact abs_le.mpr ⟨by linarith [log_le_sub_one_of_pos hy], by nlinarith⟩

/-- Quantitative avoidance estimate in a logarithmic degree window. -/
theorem power_error {k d n : ℕ} {p C : ℝ} (hk : 6 ≤ (k:ℝ)) (hn : n ≤ 3)
    (hp : 0 ≤ p) (cap : k*p ≤ 1) (wild : k*(1-k*p) ≤ 2) (hc : 0 ≤ C)
    (win : |(d:ℝ)-2*k*log k| ≤ C*log k)
    (small : (6*C+60)*(log k/k) ≤ 1/2) :
    |(k:ℝ)^(2*n)*(1-n*p)^d-1| ≤ (12*C+120)*(log k/k) := by
  have l : 0 < (k:ℝ) := by linarith
  have m := log_nonneg (show 1 ≤ (k:ℝ) by linarith)
  have a : (n:ℝ) ≤ 3 := by exact_mod_cast hn
  have pn : (n:ℝ)*p ≤ 3/k := (le_div_iff₀ l).mpr (by
    linarith [mul_le_mul a cap (by positivity) (by norm_num)])
  have z : 1/2 ≤ 1-(n:ℝ)*p := by
    have b : 3/(k:ℝ) ≤ 1/2 := by field_simp; linarith
    linarith
  have x : 0 < 1-(n:ℝ)*p := by linarith
  have q : (n:ℝ)*(1-k*p) ≤ 6/k := (le_div_iff₀ l).mpr (by
    linarith [mul_le_mul a wild (mul_nonneg l.le (sub_nonneg.mpr cap)) (by norm_num)])
  obtain ⟨wl,wh⟩ := abs_le.mp win
  let u := (6*C+60)*(log k/k)
  have lo : 2*n*log k - (d:ℝ)*(n*p) ≤ (3*C+12)*(log k/k) := by
    have b := mul_le_mul_of_nonneg_right wl (show 0 ≤ n*p by positivity)
    have c := mul_le_mul_of_nonneg_left q m
    have e := mul_le_mul_of_nonneg_left pn (mul_nonneg hc m)
    simp only [div_eq_mul_inv] at c e ⊢
    linarith only [b,c,e]
  have up : d*((n:ℝ)*p) - 2*n*log k*(1-n*p) ≤ (3*C+18)*(log k/k) := by
    have b := mul_le_mul_of_nonneg_right wh (show 0 ≤ n*p by positivity)
    have c := mul_le_mul_of_nonneg_left pn (mul_nonneg hc m)
    have e := mul_le_mul_of_nonneg_left (mul_le_mul a pn (by positivity) (by norm_num)) m
    have g := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) m) (sub_nonneg.mpr cap)
    simp only [div_eq_mul_inv] at c e ⊢
    linarith only [b,c,e,g]
  have h : |log ((k:ℝ)^(2*n)*(1-n*p)^d)| ≤ u := by
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow]
    push_cast
    have l₀ := log_le_sub_one_of_pos x
    have l₁ := one_sub_inv_le_log_of_pos x
    have g : -(n*p) ≤ log (1-n*p)*(1-n*p) := by
      have a := mul_le_mul_of_nonneg_right l₁ x.le
      rw [sub_mul,inv_mul_cancel₀ x.ne'] at a
      linarith
    have up' : (3*C+18)*(log k/k) ≤ u/2 := by
      unfold u; linarith only [div_nonneg m l.le]
    have lo' : (3*C+12)*(log k/k) ≤ u := by
      unfold u; linarith only [div_nonneg m l.le,mul_nonneg hc (div_nonneg m l.le)]
    refine abs_le.mpr ⟨?_,?_⟩
    · apply le_of_mul_le_mul_right _ x
      have un : 0 ≤ u := by unfold u; positivity
      linarith only [up,up',mul_le_mul_of_nonneg_left z un,
        mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) d)]
    · linarith only [lo,lo',mul_le_mul_of_nonneg_left l₀ (Nat.cast_nonneg (α:=ℝ) d)]
  exact (ratio_control (by positivity) (by positivity) small h).trans_eq
    (by ring)

end Response.Regular

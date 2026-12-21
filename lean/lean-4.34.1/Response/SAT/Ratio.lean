module

public import Response.SAT.Disk
public import Response.SAT.Back
@[expose] public section
open Complex
noncomputable section
namespace Response.SAT.Disk

def ratio (z x y : ℂ) := z^2/(x^3*y)

theorem ratio_le {A X Y : ℂ} {c a x y : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (hx : 0 < x) (hy : 0 < y)
    (hp : ‖A‖*x^2 ≤ c*a*‖X‖^2) (hq : ‖A‖*y^2 ≤ c*a*‖Y‖^2) :
    ‖ratio A X Y‖ ≤ c^2 * (a^2/(x^3*y)) := by
  rw [ratio,norm_div,norm_mul,norm_pow,norm_pow]
  by_cases hh : ‖X‖^3*‖Y‖ = 0
  · rw [hh,div_zero]; positivity
  have ht := mul_le_mul (pow_le_pow_left₀ (by positivity) hp 3) hq
    (by positivity) (by positivity)
  rw [← mul_div_assoc,div_le_div_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hh)) (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [ht]

variable {r k p : ℂ} {a b w : ℝ}

theorem minor (hk : -(1:ℝ)/2 ≤ k.re) (hw : 0 ≤ w) (ht : w ≤ 1) :
    ‖k‖ * (1+(if ‖k‖ ≤ 2 then 0 else ‖k‖)*w)^2 ≤
      (8/3) * (if ‖k‖ ≤ 2 then 1 else ‖k‖) * ‖1+k*w‖^2 := by
  obtain ⟨hl,hu⟩ := minus_estimate hk hw ht
  split
  · rename_i h
    linarith [hl h]
  · rename_i h
    nlinarith only [mul_le_mul_of_nonneg_left (hu (le_of_not_ge h)) (norm_nonneg k)]

def negTest (k : ℂ) (u v x y : ℝ) :=
  ratio k (1+k*↑(u*x)) (1+k*↑(v*y))

def backTest (k : ℝ) (u v x y : ℝ) :=
  if k ≤ 2 then (1:ℝ) else backward k u v x y

theorem neg_bound (hk : -(1:ℝ)/2 ≤ k.re) {u v x y : ℝ}
    (hu : u*x ∈ Set.Icc (0:ℝ) 1) (hv : v*y ∈ Set.Icc (0:ℝ) 1) :
    ‖negTest k u v x y‖ ≤ 64/9 * backTest ‖k‖ u v x y := by
  have hj (w : ℝ) (h : 0 ≤ w) : 0 < 1+(if ‖k‖ ≤ 2 then 0 else ‖k‖)*w := by
    split <;> positivity
  have h := ratio_le (by norm_num : (0:ℝ) ≤ 8/3)
    (show 0 ≤ if ‖k‖ ≤ 2 then 1 else ‖k‖ by split <;> positivity)
    (hj _ hu.1) (hj _ hv.1) (minor hk hu.1 hu.2) (minor hk hv.1 hv.2)
  by_cases he : ‖k‖ ≤ 2
  · norm_num [negTest,backTest,he] at h ⊢
    exact h
  norm_num [negTest,backTest,he,backward,mul_assoc] at h ⊢
  exact h
end Response.SAT.Disk

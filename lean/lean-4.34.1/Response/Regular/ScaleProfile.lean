module

public import Response.Regular.ReferenceProfile
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C]

theorem squareProfile.mono {v : Labels C → ℝ} {a b A B : ℝ}
    (h : squareProfile v a b) (l : a ≤ A) (r : b ≤ B) : squareProfile v A B :=
  ⟨h.1.trans l,h.2.1.trans l,h.2.2.1.trans l,h.2.2.2.trans r⟩

theorem scale_profile {v : Labels C → ℝ} {U k e D : ℝ}
    (h : squareProfile v (512*U*e + 147456*D) (512*1*e + 147456*D))
    (hk : 1 ≤ k) (hu : 64/k ≤ U) (he : 0 ≤ e) (hd : 0 ≤ D) :
    squareProfile v (150000*U*(Real.sqrt (k*D+e))^2)
      (150000*(Real.sqrt (k*D+e))^2) := by
  have p : 0 < k := by linarith
  have u : 0 ≤ U := le_trans (by positivity) hu
  have m := mul_le_mul_of_nonneg_right ((div_le_iff₀ p).mp hu) hd
  rw [Real.sq_sqrt (by positivity)]
  refine h.mono ?_ ?_
  · linarith only [m,hd,mul_nonneg u he]
  · linarith only [he,hd,mul_le_mul_of_nonneg_right hk hd]

end Response.Regular

module

public import CriticalQueryTrueResidualForestKernelPerturb
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

theorem forest_host_transition_absdiff (H : Finset X) (A : X→X→ℝ) (D : ℝ) (x : X)
    (hA : ∀ y ∈ H, 0 ≤ A x y) (hd : 0 < forestHostDegree H A x) (hD : 0 < D) :
    forestRowAbs H (fun y z=>forestHostTransition H A y z-A y z/D) x =
      |1-forestHostDegree H A x / D| := by
  unfold forestRowAbs forestHostTransition
  let d := forestHostDegree H A x
  calc
    _ = ∑ y ∈ H, A x y * |1/d-1/D| := by
      apply sum_congr rfl
      intro y hy
      rw [← abs_of_nonneg (hA y hy), ← abs_mul]
      congr 1
      ring
    _ = d * |1/d-1/D| := by rw [←sum_mul]; rfl
    _ = |d| * |1/d-1/D| := by rw [abs_of_nonneg hd.le]
    _ = _ := by
      rw [← abs_mul]
      congr 1
      have hd' : d ≠ 0 := ne_of_gt hd
      change d * (1/d-1/D) = 1-d/D
      field_simp [hd',hD.ne']

theorem forest_host_stationary_uniform_absdiff (H : Finset X) (A : X→X→ℝ)
    (D δ : ℝ) (hD : 0 < D) (hN : 0 < (H.card : ℝ))
    (hav : ∑ y ∈ H,forestHostDegree H A y = (H.card:ℝ)*D)
    (hclose : ∀ x ∈ H, |1-forestHostDegree H A x/D| ≤ δ) :
    (∑ y ∈ H, |forestHostStationary H A y - 1/(H.card:ℝ)|) ≤ δ := by
  calc
    _ = ∑ y ∈ H, |1-forestHostDegree H A y/D|/(H.card:ℝ) := by
      apply sum_congr rfl
      intro y hy
      unfold forestHostStationary
      rw [hav, ← abs_of_nonneg hN.le,← abs_div, ← abs_neg]
      congr 1
      rw [abs_of_nonneg hN.le]
      field_simp [hD.ne',hN.ne']; ring
    _ ≤ ∑ y ∈ H, δ/(H.card:ℝ) :=
      sum_le_sum (fun y hy=>div_le_div_of_nonneg_right (hclose y hy) hN.le)
    _ = δ := by
      simp only [sum_const,nsmul_eq_mul]
      field_simp [hN.ne']

end
end JSP960.CriticalQuery.FixedSample

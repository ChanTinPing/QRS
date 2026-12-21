module

public import CriticalQueryTrueResidualForestKernelLeverage
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

theorem forest_host_centered_leverage (H : Finset X) (A : X→X→ℝ) (D : ℝ)
    (hD : 0 < D) (hN : 0 < (H.card : ℝ))
    (hav : ∑ y ∈ H, forestHostDegree H A y = (H.card:ℝ)*D)
    (hA0 : ∀ x ∈ H, ∀ y ∈ H, 0 ≤ A x y)
    (hA1 : ∀ x ∈ H, ∀ y ∈ H, A x y ≤ 1)
    (hmin : ∀ x ∈ H,D/2 ≤ forestHostDegree H A x)
    (x : X) (hx : x ∈ H) :
    (∑ y ∈ H,(forestHostTransition H A x y-forestHostStationary H A y)^2 /
      forestHostStationary H A y) ≤ 4*(H.card:ℝ)/D-1 := by
  have hd : ∀ x ∈ H,0<forestHostDegree H A x := fun x hx=>(half_pos hD).trans_le (hmin x hx)
  have hZ : 0 < ∑ x ∈ H,forestHostDegree H A x := by rw [hav]; positivity
  refine forest_centered_row_leverage H _ _ _ (fun y hy=>div_pos (hd y hy) hZ)
    (forest_host_stationary_sum H A hZ.ne') (fun y hy=>div_nonneg (hA0 x hx y hy) (hd x hx).le)
    (forest_host_transition_sum H A x (hd x hx).ne') ?_
  intro y hy
  unfold forestHostTransition forestHostStationary
  rw [hav]
  let d := forestHostDegree H A x
  let v := forestHostDegree H A y
  change A x y / d / (v / ((H.card:ℝ)*D)) ≤ 4*(H.card:ℝ)/D
  have hden : D^2/4 ≤ d*v := by
    have hh := mul_le_mul (hmin x hx) (hmin y hy) (half_pos hD).le (hd x hx).le
    nlinarith only [hh]
  have he : A x y / d / (v / ((H.card:ℝ)*D)) = A x y*((H.card:ℝ)*D)/(d*v) := by
    field_simp [(hd x hx).ne',(hd y hy).ne',hN.ne',hD.ne']
  rw [he]
  apply (div_le_iff₀ (mul_pos (hd x hx) (hd y hy))).2
  calc
    _ ≤ (H.card:ℝ)*D := by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (hA1 x hx y hy) (mul_nonneg hN.le hD.le)
    _ = 4*(H.card:ℝ)/D*(D^2/4) := by field_simp [hD.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

end
end JSP960.CriticalQuery.FixedSample

module

public import CriticalQueryTrueResidualForestHostOrdinary
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

/-- Exact error ledger when replacing the actual degree-normalized reversible
two-step kernel by ordinary codegrees divided by D². This reduces the question
to a physical row estimate; it does not assert that such absolute rows are
small in a host with order-one typical codegree. -/
theorem forest_host_centered_row_from_ordinary (H : Finset X) (A : X→X→ℝ)
    (D δ e : ℝ) (hD : 0 < D) (hN : 0 < (H.card : ℝ)) (hδ : 0 ≤ δ)
    (hA : ∀ x ∈ H, ∀ y ∈ H, 0 ≤ A x y) (hd : ∀ x ∈ H, 0 < forestHostDegree H A x)
    (hav : ∑ y ∈ H, forestHostDegree H A y = (H.card:ℝ)*D)
    (hclose : ∀ x ∈ H, |1-forestHostDegree H A x/D| ≤ δ)
    (hC : ∀ x ∈ H, ∑ y ∈ H, |(∑ z ∈ H,A x z*A z y)/D^2-1/(H.card:ℝ)| ≤ e)
    (x : X) (hx : x ∈ H) :
    forestRowAbs H (forestKernelSquareCentered H (forestHostStationary H A)
      (forestHostTransition H A)) x ≤ δ*(2+δ)+e+δ := by
  let P := forestHostTransition H A
  let B := fun x y => A x y/D
  let w := forestHostStationary H A
  have hP : ∀ y ∈ H, forestRowAbs H P y ≤ 1 := by
    intro y hy
    unfold forestRowAbs
    have he : (∑ z ∈ H, |P y z|) = ∑ z ∈ H, P y z :=
      sum_congr rfl (fun z hz=>abs_of_nonneg (div_nonneg (hA y hy z hz) (hd y hy).le))
    rw [he,forest_host_transition_sum H A y (hd y hy).ne']
  have hB : ∀ y ∈ H, forestRowAbs H B y ≤ 1+δ := by
    intro y hy
    unfold forestRowAbs
    have he : (∑ z ∈ H, |B y z|) = forestHostDegree H A y / D := by
      unfold forestHostDegree
      rw [sum_div]
      exact sum_congr rfl (fun z hz=>abs_of_nonneg (div_nonneg (hA y hy z hz) hD.le))
    rw [he]
    have hh := (neg_abs_le (1-forestHostDegree H A y/D)).trans' (neg_le_neg (hclose y hy))
    linarith
  have hE : ∀ y ∈ H, forestRowAbs H (fun y z=>P y z-B y z) y ≤ δ := by
    intro y hy
    rw [forest_host_transition_absdiff H A D y (hA y hy) (hd y hy) hD]
    exact hclose y hy
  have hp := forest_kernel_square_perturb H P B x hx 1 (1+δ) δ hδ hP hB hE
  have hh : forestRowAbs H (fun y z=>forestKernelMul H B B y z-1/(H.card:ℝ)) x ≤ e := by
    unfold forestRowAbs forestKernelMul
    have he : ∀ j, (∑ v ∈ H, B x v * B v j) = (∑ v ∈ H,A x v*A v j)/D^2 := by
      intro j
      rw [sum_div]
      exact sum_congr rfl (fun v _=>by unfold B; ring)
    simpa only [he] using hC x hx
  have hw : forestRowAbs H (fun _ z=>1/(H.card:ℝ)-w z) x ≤ δ := by
    unfold forestRowAbs
    simpa only [abs_sub_comm] using forest_host_stationary_uniform_absdiff H A D δ hD hN hav hclose
  have hEq : ∀ y z, forestKernelSquareCentered H w P y z =
      ((forestKernelMul H P P y z-forestKernelMul H B B y z) +
      (forestKernelMul H B B y z-1/(H.card:ℝ)))+(1/(H.card:ℝ)-w z) := by
    intro y z
    unfold forestKernelSquareCentered forestKernelMul
    ring
  change forestRowAbs H (forestKernelSquareCentered H w P) x ≤ _
  rw [funext (fun y => funext (hEq y))]
  refine (forest_row_abs_add H _ _ x).trans ?_
  have hj := forest_row_abs_add H
    (fun y z=>forestKernelMul H P P y z-forestKernelMul H B B y z)
    (fun y z=>forestKernelMul H B B y z-1/(H.card:ℝ)) x
  nlinarith only [hp,hh,hw,hj]

end
end JSP960.CriticalQuery.FixedSample

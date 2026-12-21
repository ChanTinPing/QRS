module

public import CriticalQueryTrueResidualForestHostKernel
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

def forestKernelMul (H : Finset X) (A B : X → X → ℝ) (x z : X) : ℝ :=
  ∑ y ∈ H, A x y * B y z

def forestRowAbs (H : Finset X) (A : X → X → ℝ) (x : X) : ℝ :=
  ∑ y ∈ H, |A x y|

theorem forest_row_mul_abs (H : Finset X) (A B : X→X→ℝ) (x : X) (b : ℝ)
    (hB : ∀ y ∈ H, forestRowAbs H B y ≤ b) :
    forestRowAbs H (forestKernelMul H A B) x ≤ forestRowAbs H A x * b := by
  unfold forestRowAbs forestKernelMul
  calc
    _ ≤ ∑ z ∈ H, ∑ y ∈ H, |A x y| * |B y z| := by
      apply sum_le_sum
      intro z hz
      simpa only [abs_mul] using abs_sum_le_sum_abs (fun y => A x y * B y z) H
    _ = ∑ y ∈ H, |A x y| * forestRowAbs H B y := by
      rw [sum_comm]
      simp only [forestRowAbs, mul_sum]
    _ ≤ _ := by
      rw [sum_mul]
      exact sum_le_sum (fun y hy=>mul_le_mul_of_nonneg_left (hB y hy) (abs_nonneg _))

theorem forest_row_abs_add (H : Finset X) (A B : X→X→ℝ) (x : X) :
    forestRowAbs H (fun y z=>A y z+B y z) x ≤ forestRowAbs H A x+forestRowAbs H B x := by
  unfold forestRowAbs
  rw [←sum_add_distrib]
  exact sum_le_sum (fun y hy=>abs_add_le _ _)

theorem forest_kernel_square_perturb (H : Finset X) (P B : X→X→ℝ) (x : X) (hx : x ∈ H)
    (p b d : ℝ) (hd : 0 ≤ d)
    (hP : ∀ y ∈ H, forestRowAbs H P y ≤ p)
    (hB : ∀ y ∈ H, forestRowAbs H B y ≤ b)
    (hE : ∀ y ∈ H, forestRowAbs H (fun x z=>P x z-B x z) y ≤ d) :
    forestRowAbs H (fun y z => forestKernelMul H P P y z-forestKernelMul H B B y z) x ≤ d*(p+b) := by
  let E := fun y z => P y z-B y z
  have he : ∀ y z, forestKernelMul H P P y z-forestKernelMul H B B y z =
      forestKernelMul H E P y z + forestKernelMul H B E y z := by
    intro y z
    unfold forestKernelMul
    rw [←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl (fun v hv=>by unfold E; ring)
  simp only [he]
  calc
    _ ≤ forestRowAbs H (forestKernelMul H E P) x + forestRowAbs H (forestKernelMul H B E) x :=
      forest_row_abs_add H _ _ x
    _ ≤ forestRowAbs H E x * p + forestRowAbs H B x * d :=
      add_le_add (forest_row_mul_abs H E P x p hP) (forest_row_mul_abs H B E x d hE)
    _ ≤ _ := by
      have hp : 0 ≤ p := (sum_nonneg (fun _ _=>abs_nonneg _) : 0 ≤ forestRowAbs H P x).trans (hP x hx)
      have hs := add_le_add (mul_le_mul_of_nonneg_right (hE x hx) hp)
        (mul_le_mul_of_nonneg_right (hB x hx) hd)
      nlinarith only [hs]

end
end JSP960.CriticalQuery.FixedSample

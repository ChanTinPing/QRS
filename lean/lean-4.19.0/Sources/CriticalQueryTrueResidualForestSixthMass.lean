module

public import CriticalQueryTrueResidualForestSixthOperator
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

def forestClosedSixMass (H : Finset X) (A : X→X→ℝ) : ℝ :=
  ∑ x ∈ H,∑ y ∈ H,forestKernelCube H A x y*forestKernelCube H A y x

theorem forest_cube_symm (H : Finset X) (A : X→X→ℝ)
    (hA : ∀ x∈H,∀ y∈H,A x y=A y x) (x y : X) (hx : x∈H) (hy : y∈H) :
    forestKernelCube H A x y = forestKernelCube H A y x := by
  simp only [forestKernelCube,forestKernelMul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  rw [hA x hx b hb,hA b hb a ha,hA a ha y hy]
  ring

theorem forest_closed_six_is_frob (H : Finset X) (A : X→X→ℝ)
    (hA : ∀ x∈H,∀ y∈H,A x y=A y x) :
    forestClosedSixMass H A = forestFrobSq H (forestKernelCube H A) := by
  unfold forestClosedSixMass forestFrobSq
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  rw [pow_two,forest_cube_symm H A hA y x hy hx]

/-- Deterministic nonnegativity of the sixth-walk excess over degree mean.
This holds even on the bad host event, so averaging need not discard
the bad hosts or assume their trace is small. -/
theorem forest_sixth_at_least_degree_mean (H : Finset X) (A : X→X→ℝ)
    (hN : 0<(H.card:ℝ)) (hA : ∀ x∈H,∀ y∈H,A x y=A y x)
    (D : ℝ) (hav : ∑ x ∈ H,forestHostDegree H A x=(H.card:ℝ)*D) :
    D^6≤forestClosedSixMass H A := by
  let n := (H.card:ℝ)
  let f : X→ℝ := fun _=>1
  let g := forestKernelApply H A f
  have hf : forestSq H f=n := by simp [f,forestSq,n,nsmul_eq_mul]
  have hInner : forestInner H f g=n*D := by
    simp only [forestInner,f,one_mul,g,forestKernelApply,mul_one]
    exact hav
  have h1 := forest_inner_square H f g
  rw [hInner,hf] at h1
  have h1' : n*D^2≤forestSq H g := by
    apply (mul_le_mul_iff_left₀ hN).mp
    calc
      _ = (n*D)^2 := by ring
      _ ≤ n*forestSq H g := h1
      _ = _ := by ring
  have h3 := forest_symmetric_three_step_interp H A hA f
  have he : forestKernelIterate H A f 3=forestKernelApply H (forestKernelCube H A) f :=
    funext (fun x=>(forest_kernel_cube_apply H A f x).symm)
  rw [hf,he] at h3
  have h6 := forest_frob_bounds_sq H (forestKernelCube H A) f
  rw [hf,←forest_closed_six_is_frob H A hA] at h6
  have hnn : 0<n^3 := pow_pos hN _
  apply (mul_le_mul_iff_right₀ hnn).mp
  calc
    _ = (n*D^2)^3 := by ring
    _ ≤ (forestSq H g)^3 := pow_le_pow_left₀ (mul_nonneg hN.le (sq_nonneg _)) h1' _
    _ ≤ n^2*forestSq H (forestKernelApply H (forestKernelCube H A) f) := h3
    _ ≤ n^2*(forestClosedSixMass H A*n) := mul_le_mul_of_nonneg_left h6 (sq_nonneg _)
    _ = _ := by ring

/-- Count the sixth walks with all six sites explicit. This is the interface
for partitioning injective cycle embeddings from repeated-site walks. -/
theorem forest_closed_six_explicit (H : Finset X) (A : X→X→ℝ) :
    forestClosedSixMass H A =
      ∑ x ∈ H,∑ y ∈ H,∑ w ∈ H,∑ z ∈ H,∑ u ∈ H,∑ v ∈ H,
        A x u * A u v * A v y * A y w * A w z * A z x := by
  unfold forestClosedSixMass forestKernelCube forestKernelMul
  simp only [mul_sum,sum_mul]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  apply sum_congr rfl
  intro w hw
  apply sum_congr rfl
  intro z hz
  apply sum_congr rfl
  intro u hu
  exact sum_congr rfl (fun v hv=>by ring)

end
end JSP960.CriticalQuery.FixedSample

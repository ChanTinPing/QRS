module

public import CriticalQueryTrueResidualForestSixthFrobenius
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

theorem forest_min_degree_walk_power (H : Finset X) (A : X→X→ℝ) (m : ℝ)
    (hm : 0≤m) (hA : ∀ x ∈ H,∀ y ∈ H,0≤A x y)
    (hdeg : ∀ x ∈ H,m≤forestHostDegree H A x)
    (k : ℕ) (x : X) (hx : x∈H) :
    m^k≤forestKernelIterate H A (fun _=>1) k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k hk =>
    unfold forestKernelIterate forestKernelApply
    calc
      _ = m*(m^k) := by rw [pow_succ']
      _ ≤ forestHostDegree H A x*(m^k) := mul_le_mul_of_nonneg_right (hdeg x hx) (pow_nonneg hm _)
      _ = ∑ y ∈ H,A x y*(m^k) := by rw [forestHostDegree,sum_mul]
      _ ≤ _ := sum_le_sum (fun y hy=>mul_le_mul_of_nonneg_left (hk y hy) (hA x hx y hy))

/-- For a nonnegative degree-regular host, the centered three-walk
Frobenius norm is bounded by the *uncentered* closed-six-walk excess
and a quantitative lower degree correction. -/
theorem forest_centered_cube_frob_from_walks (H : Finset X) (A : X→X→ℝ)
    (D η : ℝ) (hD : 0<D) (hN : 0<(H.card:ℝ)) (hη1 : η≤1)
    (hA : ∀ x ∈ H,∀ y ∈ H,0≤A x y)
    (hdeg : ∀ x ∈ H,D*(1-η)≤forestHostDegree H A x) :
    forestFrobSq H (fun x y=>forestKernelCube H A x y-D^3/(H.card:ℝ)) ≤
      forestFrobSq H (forestKernelCube H A)-D^6+6*η*D^6 := by
  let C := forestKernelCube H A
  let n := (H.card:ℝ)
  let u := D^3/n
  have hx : ∀ x ∈ H,(D*(1-η))^3≤∑ y ∈ H,C x y := by
    intro x hx
    have he := forest_min_degree_walk_power H A (D*(1-η)) (mul_nonneg hD.le (sub_nonneg.mpr hη1)) hA hdeg 3 x hx
    rw [←forest_kernel_cube_apply] at he
    simpa only [forestKernelApply,C,mul_one] using he
  have hsum : n*(D*(1-η))^3≤∑ x ∈ H,∑ y ∈ H,C x y := by
    exact (by simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hx)
  have he : forestFrobSq H (fun x y=>C x y-u) =
      forestFrobSq H C - 2*u*(∑ x ∈ H,∑ y ∈ H,C x y)+n^2*u^2 := by
    unfold forestFrobSq
    have hpoint : ∀ x y,(C x y-u)^2=C x y^2-2*u*C x y+u^2 := fun x y=>by ring
    simp only [hpoint,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul]
    unfold n
    ring
  have hconst : n^2*u^2=D^6 := by unfold u; field_simp [show n ≠ 0 from hN.ne']; ring
  have hcross : 2*u*(n*(D*(1-η))^3)=2*D^6*(1-η)^3 := by
    unfold u
    field_simp [show n ≠ 0 from hN.ne']
    ring
  have ht : 0≤2*u := by unfold u n; positivity
  change forestFrobSq H (fun x y=>C x y-u) ≤ forestFrobSq H C-D^6+6*η*D^6
  rw [he,hconst]
  have hmain := mul_le_mul_of_nonneg_left hsum ht
  rw [hcross] at hmain
  have hbern : 1-3*η≤(1-η)^3 := by
    nlinarith only [mul_nonneg (sq_nonneg η) (show 0≤3-η by linarith)]
  have hh := mul_le_mul_of_nonneg_left hbern (show 0≤2*D^6 by positivity)
  linarith only [hmain,hh]

end
end JSP960.CriticalQuery.FixedSample

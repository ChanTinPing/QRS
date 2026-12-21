module

public import CriticalQueryTrueResidualForestSixthTrace
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

theorem forest_uniform_demean_sq (H : Finset X) (f : X→ℝ) (hN : 0<(H.card:ℝ)) :
    (∑ x ∈ H,(f x-forestUniformMean H f)) = 0 ∧
    forestSq H (fun x=>f x-forestUniformMean H f) ≤ forestSq H f := by
  let n := (H.card:ℝ)
  let u := forestUniformMean H f
  have hu : (∑ x ∈ H,f x)=n*u := by unfold u forestUniformMean; field_simp [hN.ne']; ring
  constructor
  · rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hu]
    change n*u-n*u=0
    exact sub_self _
  · have he : forestSq H (fun x=>f x-u)=forestSq H f-n*u^2 := by
      unfold forestSq
      have h : ∀ x,(f x-u)^2=(f x)^2-2*u*f x+u^2 := fun x=>by ring
      simp only [h,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,hu]
      unfold n
      ring
    rw [he]
    exact sub_le_self _ (mul_nonneg hN.le (sq_nonneg _))

/-- Static graph operator bound at the actual degree center, deduced from
the sixth uncentered walk count and pointwise degree errors. No eigendec-
omposition, moment limit or direct cancellation assumption is used. -/
theorem forest_signed_operator_of_sixth (H : Finset X) (A : X→X→ℝ)
    (D η L : ℝ) (hD : 0<D) (hN : 0<(H.card:ℝ)) (hη1 : η≤1)
    (hA : ∀ x∈H,∀ y∈H,0≤A x y)
    (hSym : ∀ x∈H,∀ y∈H,A x y=A y x)
    (hdeg : ∀ x∈H,|forestHostDegree H A x-D|≤η*D)
    (hSix : forestFrobSq H (forestKernelCube H A)-D^6+6*η*D^6≤L^6)
    (f : X→ℝ) :
    forestSq H (forestKernelApply H (fun x y=>A x y-D/(H.card:ℝ)) f) ≤
      2*(L^2+(η*D)^2)*forestSq H f := by
  let n := (H.card:ℝ)
  let u := forestUniformMean H f
  let f0 := fun x=>f x-u
  let g := forestKernelApply H A f0
  let h := fun x=>u*(forestHostDegree H A x-D)
  have hmin : ∀ x∈H,D*(1-η)≤forestHostDegree H A x := by
    intro x hx
    have h := (abs_le.mp (hdeg x hx)).1
    linarith only [h]
  have hF : forestFrobSq H (fun x y=>forestKernelCube H A x y-D^3/(H.card:ℝ))≤L^6 :=
    (forest_centered_cube_frob_from_walks H A D η hD hN hη1 hA hmin).trans hSix
  have hf0 := forest_uniform_demean_sq H f hN
  have hg : forestSq H g≤L^2*forestSq H f :=
    (forest_zero_mean_operator_of_cube H A hSym f0 hf0.1 (D^3/n) L hF).trans
      (mul_le_mul_of_nonneg_left hf0.2 (sq_nonneg _))
  have hm : n*u^2≤forestSq H f := by
    have h := forest_uniform_mean_square H f hN
    change u^2 ≤ forestSq H f/n at h
    rw [mul_comm]
    exact (le_div_iff₀ hN).mp h
  have hh : forestSq H h≤(η*D)^2*forestSq H f := by
    unfold forestSq
    calc
      _ ≤ ∑ x ∈ H,u^2*(η*D)^2 := by
        apply sum_le_sum
        intro x hx
        dsimp only [h]
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        rw [←sq_abs (forestHostDegree H A x-D)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hdeg x hx) _
      _ = (η*D)^2*(n*u^2) := by simp only [sum_const,nsmul_eq_mul,n]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (sq_nonneg _)
  have he : ∀ x,forestKernelApply H (fun x y=>A x y-D/n) f x = g x+h x := by
    intro x
    change (∑ y ∈ H,(A x y-D/n)*f y) =
      (∑ y ∈ H,A x y*(f y-u))+u*(forestHostDegree H A x-D)
    have hu : D/n*(∑ y ∈ H,f y)=D*u := by unfold u forestUniformMean n; ring
    simp only [forestHostDegree,sub_mul,mul_sub,sum_sub_distrib,←sum_mul,←mul_sum,hu]
    ring
  change forestSq H (forestKernelApply H (fun x y=>A x y-D/n) f)≤_
  unfold forestSq
  simp only [he]
  calc
    _ ≤ ∑ x ∈ H,2*((g x)^2+(h x)^2) :=
      sum_le_sum (fun x hx=>by nlinarith only [sq_nonneg (g x-h x)])
    _ = 2*(forestSq H g+forestSq H h) := by simp only [forestSq,←mul_sum,sum_add_distrib]
    _ ≤ 2*(L^2*forestSq H f+(η*D)^2*forestSq H f) :=
      mul_le_mul_of_nonneg_left (add_le_add hg hh) (by norm_num)
    _ = _ := by simp only [forestSq]; ring

end
end JSP960.CriticalQuery.FixedSample

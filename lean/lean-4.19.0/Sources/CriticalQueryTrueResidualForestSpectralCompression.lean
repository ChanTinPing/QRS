module

public import CriticalQueryTrueResidualForestSpectralTransfer
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

/-- Principal compression by zero extension. The set can be an arbitrary
randomly revealed hole; the inequality is simultaneous for all subsets. -/
theorem forest_signed_kernel_compression (H R : Finset X) (hHR : H⊆R)
    (A : X→X→ℝ) (L : ℝ)
    (hOp : ∀ f : X→ℝ, (∑ x ∈ R,(forestKernelApply R A f x)^2)≤L^2*(∑ x ∈ R,(f x)^2))
    (f : X→ℝ) :
    (∑ x ∈ H,(forestKernelApply H A f x)^2)≤L^2*(∑ x ∈ H,(f x)^2) := by
  classical
  let g := fun x=>if x∈H then f x else 0
  have hEq : ∀ x,forestKernelApply R A g x=forestKernelApply H A f x := by
    intro x
    unfold forestKernelApply
    have he : (∑ y ∈ R,A x y*g y)=∑ y ∈ R,if y∈H then A x y*f y else 0 := by
      apply sum_congr rfl
      intro y hy
      by_cases hv : y∈H <;> simp [g,hv]
    rw [he,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hHR]
  have hN : (∑ x ∈ R,(g x)^2)=∑ x ∈ H,(f x)^2 := by
    have he : (∑ x ∈ R,(g x)^2)=∑ x ∈ R,if x∈H then (f x)^2 else 0 := by
      apply sum_congr rfl
      intro x hx
      by_cases hy : x∈H <;> simp [g,hy]
    rw [he,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hHR]
  calc
    _ = ∑ x ∈ H,(forestKernelApply R A g x)^2 :=
      sum_congr rfl (fun x hx=>by rw [hEq])
    _ ≤ ∑ x ∈ R,(forestKernelApply R A g x)^2 :=
      sum_le_sum_of_subset_of_nonneg hHR (fun _ _ _=>sq_nonneg _)
    _ ≤ _ := by simpa only [hN] using hOp g

/-- Recenter the compressed adjacency matrix on its actual local mean
density. The constant term is tested against the constant score, not
estimated by a sum of absolute codegree deviations. -/
theorem forest_signed_compressed_recenter (H : Finset X) (A : X→X→ℝ)
    (q D L : ℝ) (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hav : ∑ x ∈ H,forestHostDegree H A x=(H.card:ℝ)*D)
    (hOp : ∀ f : X→ℝ, (∑ x ∈ H,(forestKernelApply H (fun x y=>A x y-q) f x)^2)≤
      L^2*(∑ x ∈ H,(f x)^2)) (f : X→ℝ) :
    (∑ x ∈ H,(forestKernelApply H (fun x y=>A x y/D-1/(H.card:ℝ)) f x)^2)≤
      (2*L/D)^2*(∑ x ∈ H,(f x)^2) := by
  let n := (H.card:ℝ)
  let g := forestKernelApply H (fun x y=>A x y-q) f
  let y := forestKernelApply H (fun x y=>A x y-q) (fun _=>1)
  let a := q*n-D
  have hy : ∀ x,y x=forestHostDegree H A x-n*q := by
    intro x
    simp [y,forestKernelApply,forestHostDegree,sum_sub_distrib,nsmul_eq_mul,n]
  have hym : forestUniformMean H y = -a := by
    unfold forestUniformMean
    simp only [hy,sum_sub_distrib,sum_const,nsmul_eq_mul,hav]
    change (n*D-n*(n*q))/n=-(q*n-D)
    field_simp [show n ≠ 0 from hN.ne']; ring
  have hy2 : forestUniformMean H (fun x=>y x^2)≤L^2 := by
    have h0 := div_le_div_of_nonneg_right (hOp (fun _=>1)) hN.le
    unfold forestUniformMean
    have h1 : (∑ x ∈ H,(1:ℝ)^2)=n := by simp [n,nsmul_eq_mul]
    rw [h1] at h0
    exact h0.trans_eq (by change L^2*n/n=L^2; exact mul_div_cancel_right₀ _ hN.ne')
  have ha : a^2≤L^2 := by
    have h := (forest_uniform_mean_square H y hN).trans hy2
    rw [hym,neg_sq] at h
    exact h
  have hEq : ∀ x,forestKernelApply H (fun x y=>A x y/D-1/n) f x =
      g x/D+(a/D)*forestUniformMean H f := by
    intro x
    unfold g forestKernelApply forestUniformMean
    rw [sum_div,sum_div,mul_sum]
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro y hy
    unfold a
    field_simp [hD.ne',show n ≠ 0 from hN.ne']; ring
  let C := (a/D)*forestUniformMean H f
  have hc : (∑ _x ∈ H,C^2)≤ (L^2/D^2)*(∑ x ∈ H,f x^2) := by
    have hM := forest_uniform_mean_square H f hN
    rw [sum_const,nsmul_eq_mul]
    dsimp only [C]
    rw [mul_pow,div_pow]
    have hh := mul_le_mul (div_le_div_of_nonneg_right ha (sq_nonneg D)) hM
      (sq_nonneg _) (div_nonneg (sq_nonneg _) (sq_nonneg _))
    refine (mul_le_mul_of_nonneg_left hh hN.le).trans_eq ?_
    unfold forestUniformMean
    change n*(L^2/D^2*((∑ x ∈ H,f x^2)/n))=_
    field_simp [show n ≠ 0 from hN.ne']; ring
  have hg : (∑ x ∈ H,(g x/D)^2)≤(L^2/D^2)*(∑ x ∈ H,f x^2) := by
    simp only [div_pow,←sum_div]
    rw [show (L^2/D^2)*(∑ x ∈ H,f x^2)=L^2*(∑ x ∈ H,f x^2)/D^2 by ring]
    exact div_le_div_of_nonneg_right (hOp f) (sq_nonneg _)
  change (∑ x ∈ H,(forestKernelApply H (fun x y=>A x y/D-1/n) f x)^2)≤_
  simp only [hEq]
  calc
    _ ≤ ∑ x ∈ H, 2*((g x/D)^2+C^2) :=
      sum_le_sum (fun x hx=>by change (g x/D+C)^2≤2*((g x/D)^2+C^2); nlinarith only [sq_nonneg (g x/D-C)])
    _ = 2*((∑ x ∈ H,(g x/D)^2)+∑ _x ∈ H,C^2) := by simp only [←mul_sum,sum_add_distrib]
    _ ≤ 2*((L^2/D^2)*(∑ x ∈ H,f x^2)+(L^2/D^2)*(∑ x ∈ H,f x^2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hg hc) (by norm_num)
    _ = _ := by ring

end
end JSP960.CriticalQuery.FixedSample

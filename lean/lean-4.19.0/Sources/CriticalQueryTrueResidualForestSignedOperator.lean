module

public import CriticalQueryTrueResidualForestInducedLog
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

def forestUniformMean (H : Finset X) (f : X→ℝ) : ℝ := (∑ y ∈ H,f y)/(H.card:ℝ)

theorem forest_uniform_mean_square (H : Finset X) (f : X→ℝ) (hN : 0<(H.card:ℝ)) :
    (forestUniformMean H f)^2 ≤ forestUniformMean H (fun y=>f y^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq H f (fun _=>(1:ℝ))
  simp only [mul_one,one_pow,sum_const,nsmul_eq_mul] at h
  unfold forestUniformMean
  rw [div_pow]
  apply (div_le_div_iff₀ (pow_pos hN _) hN).2
  have h0 := mul_le_mul_of_nonneg_right h hN.le
  nlinarith only [h0]

theorem forest_host_uniform_variance_compare (H : Finset X) (A : X→X→ℝ)
    (D : ℝ) (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hav : ∑ x ∈ H,forestHostDegree H A x=(H.card:ℝ)*D)
    (hd : ∀ x ∈ H,D/2≤forestHostDegree H A x) (f : X→ℝ) :
    forestUniformMean H (fun x=>f x^2) ≤
      2*forestExpect H (forestHostStationary H A) (fun x=>f x^2) := by
  unfold forestUniformMean forestExpect forestHostStationary
  rw [hav,sum_div,mul_sum]
  apply sum_le_sum
  intro x hx
  have hS : 1/(H.card:ℝ) ≤ 2*(forestHostDegree H A x/((H.card:ℝ)*D)) := by
    have he := div_le_div_of_nonneg_right (hd x hx) (mul_nonneg hN.le hD.le)
    have ha : (D/2)/((H.card:ℝ)*D)=(1/(H.card:ℝ))/2 := by field_simp [hD.ne',hN.ne']; ring
    rw [ha] at he
    linarith only [he]
  have he := mul_le_mul_of_nonneg_right hS (sq_nonneg (f x))
  change f x^2/(H.card:ℝ)≤2*(forestHostDegree H A x/((H.card:ℝ)*D)*f x^2)
  calc
    _ = (1/(H.card:ℝ))*f x^2 := by ring
    _ ≤ _ := he
    _ = _ := by ring

theorem forest_host_centered_apply_decomp (H : Finset X) (A : X→X→ℝ)
    (D : ℝ) (hD : D≠0) (hN : (H.card:ℝ)≠0)
    (hav : ∑ y ∈ H,forestHostDegree H A y = (H.card:ℝ)*D)
    (f : X→ℝ) (x : X) (hd : forestHostDegree H A x≠0) :
    let r := fun y=>forestHostDegree H A y/D
    let B := fun x y=>A x y/D-1/(H.card:ℝ)
    forestKernelApply H (fun x y=>forestHostTransition H A x y-forestHostStationary H A y) f x =
      (D/forestHostDegree H A x)*forestKernelApply H B f x +
        ((D/forestHostDegree H A x)*(1-r x))*forestUniformMean H f +
        forestUniformMean H (fun y=>(1-r y)*f y) := by
  dsimp only
  let r := fun y=>forestHostDegree H A y/D
  let B := fun x y=>A x y/D-1/(H.card:ℝ)
  let a := D/forestHostDegree H A x
  have hCancel : a*r x=1 := by unfold a r; field_simp
  have hEq : ∀ y, (forestHostTransition H A x y-forestHostStationary H A y)*f y =
      a*(B x y*f y)+a*(1-r x)*(f y/(H.card:ℝ))+((1-r y)*f y)/(H.card:ℝ) := by
    intro y
    rw [forest_host_signed_center H A D hD hN hav x y hd]
    change (a*(B x y+((1-r x)+r x*(1-r y))/(H.card:ℝ)))*f y=_
    calc
      _ = a*(B x y*f y)+a*(1-r x)*(f y/(H.card:ℝ))+
          (a*r x)*(((1-r y)*f y)/(H.card:ℝ)) := by ring
      _ = _ := by rw [hCancel,one_mul]
  unfold forestKernelApply forestUniformMean
  simp only [hEq,sum_add_distrib,←mul_sum,←sum_div]
  rfl

end
end JSP960.CriticalQuery.FixedSample

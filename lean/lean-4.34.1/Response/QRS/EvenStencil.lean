module

public import Response.QRS.MomentQuotient
@[expose] public section

/-! A finite-difference identity for a paid agreement. Even order makes
its sign independent of the context and of the output letter. -/

open Finset Polynomial
open Response.ER.Probe (Law avg)
noncomputable section
namespace Response.QRS.Separated

def delta (m : ℕ) (a b c d : ℝ) :=
  ∑ j ∈ range (m+1), stencil m j*((c+d*(j:ℝ))^2/(a+b*(j:ℝ)))

/-- Explicit algebraic residue. The fee is a+b t, one answer's raw
mass is c+d t; all denominators on the grid must be nonzero. -/
theorem delta_eq {m : ℕ} (hm : 2 < m) {a b c d : ℝ}
    (hs : ∀ j ≤ m, a+b*(j:ℝ) ≠ 0) :
    delta m a b c d = (a*d-b*c)^2 * (-b)^(m-2) * (m.factorial:ℝ) /
      ∏ j ∈ range (m+1), (a+b*(j:ℝ)) := by
  by_cases hb : b = 0
  · subst b
    let p := (C c + C d * (X:ℝ[X]))^2 * C a⁻¹
    have h₁ : (C c+C d*(X:ℝ[X])).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
    have h₂ : p.natDegree < m := by
      unfold p
      apply lt_of_le_of_lt _ hm
      apply natDegree_mul_le.trans
      rw [natDegree_C,add_zero]
      exact natDegree_pow_le.trans (by omega)
    have he := stencil_poly_vanish p h₂ 0
    simp only [p,zero_add,eval_mul,eval_pow,eval_add,eval_C,eval_X] at he
    simpa only [delta,zero_mul,add_zero,neg_zero,zero_pow (by omega : m-2 ≠ 0),
      mul_zero,zero_div,div_eq_mul_inv] using he
  have hv : b^2 * delta m a b c d =
      (a*d-b*c)^2 * (∑ j ∈ range (m+1), stencil m j*(a+b*(j:ℝ))⁻¹) := by
    let u := 2*b*c*d-a*d^2
    let v := b*d^2
    calc
      _ = ∑ j ∈ range (m+1), (stencil m j*(u+v*j) +
            (a*d-b*c)^2*(stencil m j*(a+b*(j:ℝ))⁻¹)) := by
        rw [delta,mul_sum]
        refine sum_congr rfl fun j hj => ?_
        have h := hs j (Nat.le_of_lt_succ (mem_range.mp hj))
        unfold u v
        field_simp
        ring
      _ = _ := by rw [sum_add_distrib,stencil_vanish_affine (by omega : 1<m),
            zero_add,←mul_sum]
  have h := reciprocal_stencil m a b 0 (by simpa only [zero_add] using hs)
  simp only [zero_add] at h
  have hf : (-b)^m = b^2*(-b)^(m-2) := by
    calc
      _ = (-b)^(2+(m-2)) := by rw [Nat.add_sub_of_le hm.le]
      _ = _ := by rw [pow_add,neg_sq]
  apply mul_left_cancel₀ (pow_ne_zero 2 hb)
  rw [hv,h,hf]
  ring

theorem delta_nonneg {m : ℕ} (hm : 2 < m) (he : Even m)
    {a b c d : ℝ} (hs : ∀ j ≤ m, 0 < a+b*(j:ℝ)) :
    0 ≤ delta m a b c d := by
  rw [delta_eq hm (fun j hj => (hs j hj).ne')]
  have hf : Even (m-2) := by obtain ⟨k,hk⟩ := he; exact ⟨k-1,by omega⟩
  exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hf.pow_nonneg _))
    (Nat.cast_nonneg _)) (prod_nonneg fun j hj => (hs j (Nat.le_of_lt_succ (mem_range.mp hj))).le)

theorem delta_pos {m : ℕ} (hm : 2 < m) (he : Even m) {a b c d : ℝ}
    (hs : ∀ j ≤ m, 0 < a+b*(j:ℝ)) (hb : b ≠ 0) (hx : a*d-b*c ≠ 0) :
    0 < delta m a b c d := by
  have hp := delta_nonneg (c:=c) (d:=d) hm he hs
  exact lt_of_le_of_ne hp (Ne.symm
    (stencil_paid_square_ne_zero (by omega : 1 < m) hb hx (fun j hj => (hs j hj).ne')))

end Response.QRS.Separated

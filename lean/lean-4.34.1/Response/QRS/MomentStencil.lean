module

public import Response.QRS.MomentBase
public import Mathlib.Algebra.Group.ForwardDiff
@[expose] public section

namespace Response.QRS
open Finset Polynomial Function
open scoped fwdDiff

/-- Real coefficients of the literal forward-difference stencil. -/
def stencil (m j : ℕ) : ℝ := (-1)^(m-j)*(m.choose j:ℝ)

theorem stencil_last (m : ℕ) : stencil m m=1 := by simp [stencil]

theorem stencil_sum_difference (m : ℕ) (f : ℝ→ℝ) (x : ℝ) :
    (∑ j∈range (m+1),stencil m j*f (x+j))=(fwdDiff (1:ℝ))^[m] f x := by
  rw [fwdDiff_iter_eq_sum_shift]
  apply Finset.sum_congr rfl
  intro j _
  simp [stencil,zsmul_eq_mul,nsmul_eq_mul]

theorem stencil_poly_vanish {m : ℕ} (f : ℝ[X]) (h : f.natDegree<m) (x : ℝ) :
    (∑ j∈range (m+1),stencil m j*f.eval (x+j))=0 := by
  rw [stencil_sum_difference m f.eval x,Polynomial.fwdDiff_iter_eq_zero_of_degree_lt h]
  rfl

theorem stencil_mass_zero {m : ℕ} (hm : 0<m) : (∑ j∈range (m+1),stencil m j)=0 := by
  simpa using stencil_poly_vanish (m:=m) (f:=(1:ℝ[X])) (by simpa using hm) 0

theorem stencil_const_vanish {m : ℕ} (hm : 0<m) (c : ℝ) :
    (∑ j∈range (m+1),stencil m j*c)=0 := by
  rw [←Finset.sum_mul,stencil_mass_zero hm,zero_mul]

/-- A denominator product formula for the rational part of an observable:
no derivative theorem for the reciprocal, and no probabilistic assumptions. -/
theorem reciprocal_fwdDiff (m : ℕ) (a b x : ℝ)
    (h : ∀ j≤m,(a+b*(x+(j:ℝ)))≠0) :
    (fwdDiff (1:ℝ))^[m] (fun y=>(a+b*y)⁻¹) x =
      ((-b)^m*(m.factorial:ℝ))/(∏ j∈range (m+1),(a+b*(x+(j:ℝ)))) := by
  induction m generalizing x with
  | zero =>
    simp [Nat.factorial_zero,div_eq_inv_mul]
  | succ m ih =>
    have h0 (j : ℕ) (hj : j≤m) := h j (hj.trans (Nat.le_succ _))
    have h1 (j : ℕ) (hj : j≤m) : a+b*((x+1)+(j:ℝ))≠0 := by
      convert h (j+1) (Nat.succ_le_succ hj) using 2
      push_cast
      ring
    rw [Function.iterate_succ_apply',fwdDiff,ih (x+1) h1,ih x h0]
    let Q := ∏ j∈range m,(a+b*(x+(j+1:ℝ)))
    let L := a+b*x
    let R := a+b*(x+(m+1:ℕ))
    have hL : L≠0 := by simpa [L] using h 0 (Nat.zero_le _)
    have hR : R≠0 := h (m+1) le_rfl
    have hQ : Q≠0 := by
      dsimp [Q]
      apply Finset.prod_ne_zero_iff.2
      intro j hj
      have hJ : j+1≤m+1 := by have := Finset.mem_range.1 hj; omega
      simpa only [Nat.cast_add,Nat.cast_one] using h (j+1) hJ
    have eq1 : (∏ j∈range (m+1),(a+b*(x+1+(j:ℝ))))=Q*R := by
      rw [Finset.prod_range_succ]
      congr 1
      · apply Finset.prod_congr rfl
        intro j _
        ring
      · unfold R
        push_cast
        ring
    have eq0 : (∏ j∈range (m+1),(a+b*(x+(j:ℝ))))=Q*L := by
      rw [Finset.prod_range_succ']
      congr 1
      · apply Finset.prod_congr rfl
        intro j _
        push_cast
        ring
      · simp [L]
    rw [eq1,eq0,Finset.prod_range_succ (n:=m+1),eq0,Nat.factorial_succ,
      Nat.cast_mul,pow_succ]
    change (-b)^m*(m.factorial:ℝ)/(Q*R)-(-b)^m*(m.factorial:ℝ)/(Q*L) =
      (-b)^m*(-b)*(((m+1:ℕ):ℝ)*(m.factorial:ℝ))/(Q*L*R)
    field_simp [hQ,hR,hL]
    unfold L R
    push_cast
    ring

theorem reciprocal_stencil (m : ℕ) (a b x : ℝ)
    (h : ∀ j≤m,(a+b*(x+(j:ℝ)))≠0) :
    (∑ j∈range (m+1),stencil m j*(a+b*(x+(j:ℝ)))⁻¹) =
      ((-b)^m*(m.factorial:ℝ))/(∏ j∈range (m+1),(a+b*(x+(j:ℝ)))) := by
  rw [stencil_sum_difference m (fun y : ℝ=>(a+b*y)⁻¹) x,reciprocal_fwdDiff m a b x h]

end Response.QRS

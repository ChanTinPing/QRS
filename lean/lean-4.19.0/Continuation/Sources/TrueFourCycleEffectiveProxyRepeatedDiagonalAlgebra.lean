module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section

def effectiveProxyRowSquare {V : Type*} [Fintype V] (x : V→ℝ) : ℝ := ∑ j,(x j)^2

/-- Exact second-order remainder of the repeated-diagonal subtraction.
Factoring the difference of row squares keeps the necessary √n row
scale; there is no raw first-order diagonal bill. -/
theorem effective_proxy_row_square_square_remainder {V : Type*} [Fintype V]
    (x e : V→ℝ) {R : ℝ}
    (hX : effectiveProxyRowSquare x≤R)
    (hY : effectiveProxyRowSquare (fun j=>x j+e j)≤R) :
    effectiveProxyRowSquare (fun j=>x j+e j)^2-effectiveProxyRowSquare x^2 -
      4*effectiveProxyRowSquare x*(∑ j,x j*e j) ≤
        6*R*effectiveProxyRowSquare e := by
  let A := effectiveProxyRowSquare x
  let B := ∑ j,x j*e j
  let C := effectiveProxyRowSquare e
  let Z := effectiveProxyRowSquare (fun j=>x j+e j)
  let F (j : V) := 2*x j+e j
  have hC : 0≤C := sum_nonneg fun j _=>sq_nonneg (e j)
  have hZ : Z=A+2*B+C := by
    unfold Z A B C effectiveProxyRowSquare
    simp only [mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun j _=>by ring
  have hF : (∑ j,e j*F j)=2*B+C := by
    unfold F B C effectiveProxyRowSquare
    simp only [mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun j _=>by ring
  have hF₂ : (∑ j,(F j)^2)≤2*(A+Z) := by
    unfold F A Z effectiveProxyRowSquare
    simp only [mul_sum,←sum_add_distrib]
    exact sum_le_sum fun j _=>by nlinarith only [sq_nonneg (e j)]
  have hCS := sum_mul_sq_le_sq_mul_sq univ e F
  change (∑ j,e j*F j)^2≤C*(∑ j,(F j)^2) at hCS
  rw [hF] at hCS
  have hRem : (2*B+C)^2≤C*(2*(A+Z)) :=
    hCS.trans (mul_le_mul_of_nonneg_left hF₂ hC)
  have hAZ : C*(2*(A+Z))+2*A*C≤6*R*C := by
    have hA : A≤R := hX
    have hZ' : Z≤R := hY
    have hh := mul_le_mul_of_nonneg_right (show 4*A+2*Z≤6*R by linarith) hC
    nlinarith only [hh]
  change Z^2-A^2-4*A*B≤6*R*C
  calc
    _ = (2*B+C)^2+2*A*C := by rw [hZ]; ring
    _ ≤ _ := (add_le_add_right hRem _).trans hAZ

theorem effective_proxy_repeated_diagonal_upper {V : Type*} [Fintype V]
    (x E : V→V→ℝ) {R : ℝ}
    (hX : ∀ i,effectiveProxyRowSquare (x i)≤R)
    (hY : ∀ i,effectiveProxyRowSquare (fun j=>x i j+E i j)≤R) :
    (2*(∑ i,effectiveProxyRowSquare (fun j=>x i j+E i j)^2))-
      (2*(∑ i,effectiveProxyRowSquare (x i)^2))-
      (8*(∑ i,effectiveProxyRowSquare (x i)*(∑ j,x i j*E i j)))≤
      12*R*(∑ i,effectiveProxyRowSquare (E i)) := by
  have H := sum_le_sum (s:=univ) fun i _=>
    effective_proxy_row_square_square_remainder (x i) (E i) (hX i) (hY i)
  calc
    _ = 2*(∑ i,(effectiveProxyRowSquare (fun j=>x i j+E i j)^2-
      effectiveProxyRowSquare (x i)^2-
      4*effectiveProxyRowSquare (x i)*(∑ j,x i j*E i j))) := by
      simp only [sum_sub_distrib,mul_assoc,←mul_sum]
      ring
    _ ≤ 2*(∑ i,6*R*effectiveProxyRowSquare (E i)) := mul_le_mul_of_nonneg_left H (by norm_num)
    _ = _ := by rw [←mul_sum]; ring

#print axioms effective_proxy_row_square_square_remainder
#print axioms effective_proxy_repeated_diagonal_upper
end
end JSP960.TrueFourCycle

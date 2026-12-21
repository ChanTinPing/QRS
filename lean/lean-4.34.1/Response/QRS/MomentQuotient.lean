module

public import Response.QRS.MomentStencilLaw
@[expose] public section

namespace Response.QRS
open Finset Polynomial
open Response.ER.Probe (Law avg)

theorem stencil_vanish_affine {m : ℕ} (hm : 1<m) (a b : ℝ) :
    (∑ j∈range (m+1),stencil m j*(a+b*j))=0 := by
  have hD : ((C a+C b*(X:ℝ[X]))).natDegree < m := by
    apply lt_of_le_of_lt _ hm
    refine (natDegree_add_le _ _).trans ?_
    have h : (C b*(X:ℝ[X])).natDegree≤1 := natDegree_mul_le.trans (by simp)
    simp only [natDegree_C, max_eq_right (Nat.zero_le _)]
    exact h
  have h := stencil_poly_vanish (f:=C a+C b*X) hD 0
  simpa only [zero_add,eval_add,eval_mul,eval_C,eval_X] using h

/-- An informative affine slot with varying mass retains a nonzero
rational residue in its paid two-completion likelihood, at every finite
stencil order greater than one. -/
theorem stencil_paid_square_ne_zero {m : ℕ} (hm : 1<m) {a b c d : ℝ}
    (hb : b≠0) (hdet : a*d-b*c≠0) (hs : ∀ j≤m,a+b*(j:ℝ)≠0) :
    (∑ j∈range (m+1),stencil m j*((c+d*(j:ℝ))^2/(a+b*(j:ℝ))))≠0 := by
  let r := d/b
  let e := c-a*r
  have he : e≠0 := by
    intro h
    apply hdet
    have H : b*e=b*c-a*d := by dsimp [e,r]; field_simp [hb]
    rw [h, mul_zero] at H
    linarith only [H]
  have hquad (j : ℕ) (hj : j≤m) :
      (c+d*(j:ℝ))^2/(a+b*(j:ℝ)) =
        (r^2*a+2*r*e)+(r^2*b)*(j:ℝ)+e^2*(a+b*(j:ℝ))⁻¹ := by
    have hEq : c+d*(j:ℝ)=r*(a+b*(j:ℝ))+e := by
      dsimp [r,e]
      field_simp [hb]
      ring
    rw [hEq]
    field_simp [hs j hj]
    ring
  have hShape :
      (∑ j∈range (m+1),stencil m j*((c+d*(j:ℝ))^2/(a+b*(j:ℝ)))) =
        e^2*(∑ j∈range (m+1),stencil m j*(a+b*(j:ℝ))⁻¹) := by
    calc
      _ = ∑ j∈range (m+1),
        (stencil m j*((r^2*a+2*r*e)+(r^2*b)*(j:ℝ))+
          e^2*(stencil m j*(a+b*(j:ℝ))⁻¹)) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [hquad j (Nat.le_of_lt_succ (Finset.mem_range.1 hj))]
            ring
      _ = _ := by
        rw [Finset.sum_add_distrib,stencil_vanish_affine hm,
          ← Finset.mul_sum,zero_add]
  rw [hShape]
  apply mul_ne_zero (pow_ne_zero _ he)
  have h := reciprocal_stencil m a b 0 (by simpa only [zero_add] using hs)
  simp only [zero_add] at h
  rw [h]
  apply div_ne_zero
  · exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 hb)) (by exact_mod_cast Nat.factorial_ne_zero m)
  · exact Finset.prod_ne_zero_iff.2 fun j hj=>hs j (Nat.le_of_lt_succ (Finset.mem_range.1 hj))

/-- The actual sign parts of the stencil agree on low moments and
disagree on this paid second moment. -/
theorem stencil_paid_square_averages_differ {m : ℕ} (hm : 1<m) {a b c d : ℝ}
    (hb : b≠0) (hdet : a*d-b*c≠0) (hs : ∀ j≤m,a+b*(j:ℝ)≠0) :
    avg (stencilPlus m) (fun j=>(c+d*(j.val:ℝ))^2/(a+b*(j.val:ℝ))) ≠
      avg (stencilMinus m (by omega : 0<m)) (fun j=>(c+d*(j.val:ℝ))^2/(a+b*(j.val:ℝ))) := by
  intro h
  have H := stencil_avg_diff (m:=m) (by omega) (fun x=>(c+d*x)^2/(a+b*x))
  rw [h,sub_self] at H
  exact (div_ne_zero (stencil_paid_square_ne_zero hm hb hdet hs) (stencilNorm_pos m).ne') H.symm

end Response.QRS

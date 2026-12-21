module

public import Response.QRS.MomentStencil
@[expose] public section

namespace Response.QRS
open Finset Polynomial
open Response.ER.Probe (Law avg)

noncomputable def stencilNorm (m : ℕ) : ℝ :=
  ∑ j : Fin (m+1),max (stencil m j.val) 0

theorem stencilNorm_pos (m : ℕ) : 0<stencilNorm m := by
  have H := Finset.single_le_sum (s:=(univ : Finset (Fin (m+1))))
    (f:=fun (j : Fin (m+1))=>max (stencil m j.val) 0)
    (fun j _=>le_max_right _ _) (mem_univ (Fin.last m))
  have h := (stencil_last m)
  change max (stencil m m) 0 ≤ stencilNorm m at H
  rw [h,max_eq_left zero_le_one] at H
  exact zero_lt_one.trans_le H

theorem stencil_balance {m : ℕ} (hm : 0<m) :
    (∑ j : Fin (m+1),max (-stencil m j.val) 0)=stencilNorm m := by
  have he (j : Fin (m+1)) : max (stencil m j.val) 0-max (-stencil m j.val) 0=stencil m j.val := by
    rcases le_total 0 (stencil m j.val) with h | h
    · simp [max_eq_left h,max_eq_right (neg_nonpos.2 h)]
    · simp [max_eq_right h,max_eq_left (neg_nonneg.2 h)]
  have hs := congrArg (fun f : Fin (m+1)→ℝ=>∑ j,f j) (funext he)
  simp only [Finset.sum_sub_distrib] at hs
  rw [Fin.sum_univ_eq_sum_range,stencil_mass_zero hm] at hs
  unfold stencilNorm
  linarith only [hs]

/-- The two actual finite laws associated with a signed stencil. -/
noncomputable def stencilPlus (m : ℕ) : Law (Fin (m+1)) where
  w j := max (stencil m j.val) 0/stencilNorm m
  nonneg j := div_nonneg (le_max_right _ _) (stencilNorm_pos m).le
  total := by rw [←Finset.sum_div]; exact div_self (stencilNorm_pos m).ne'

noncomputable def stencilMinus (m : ℕ) (hm : 0<m) : Law (Fin (m+1)) where
  w j := max (-stencil m j.val) 0/stencilNorm m
  nonneg j := div_nonneg (le_max_right _ _) (stencilNorm_pos m).le
  total := by rw [←Finset.sum_div,stencil_balance hm,div_self (stencilNorm_pos m).ne']

theorem stencil_avg_diff {m : ℕ} (hm : 0<m) (f : ℝ→ℝ) :
    avg (stencilPlus m) (fun j=>f j.val) -avg (stencilMinus m hm) (fun j=>f j.val)=
      (∑ j∈range (m+1),stencil m j*f j)/stencilNorm m := by
  unfold avg stencilPlus stencilMinus
  rw [←Finset.sum_sub_distrib,Finset.sum_div,
    ← Fin.sum_univ_eq_sum_range (f:=fun j : ℕ=>stencil m j*f j/stencilNorm m)]
  apply Finset.sum_congr rfl
  intro j _
  have H : max (stencil m j) 0-max (-stencil m j) 0=stencil m j := by
    rcases le_total 0 (stencil m j) with h | h
    · simp [max_eq_left h,max_eq_right (neg_nonpos.2 h)]
    · simp [max_eq_right h,max_eq_left (neg_nonneg.2 h)]
  rw [← H,sub_mul,sub_div]
  ring

theorem stencil_avg_poly {m : ℕ} (hm : 0<m) (f : ℝ[X]) (hf : f.natDegree<m) :
    avg (stencilPlus m) (fun j=>f.eval j.val)=avg (stencilMinus m hm) (fun j=>f.eval j.val) := by
  apply sub_eq_zero.1
  rw [stencil_avg_diff hm f.eval]
  have h := stencil_poly_vanish f hf 0
  simp only [zero_add] at h
  rw [h,zero_div]

/-- Equal mixing with a common extra observation calibrates the prior
without changing the sign of any distinguishing test. -/
noncomputable def halfAnchor {X : Type} [Fintype X] (P : Law X) : Law (Option X) where
  w u := u.elim (1/2) (fun x=>P.w x/2)
  nonneg u := by cases u with
    | none => norm_num
    | some i => exact div_nonneg (P.nonneg i) (by norm_num)
  total := by
    rw [Fintype.sum_option]
    change 1/2+(∑ i,P.w i/2)=1
    rw [←Finset.sum_div,P.total]
    norm_num

theorem halfAnchor_avg {X : Type} [Fintype X] (P : Law X) (a : ℝ) (f : X→ℝ) :
    avg (halfAnchor P) (fun x=>x.elim a f)=(a+avg P f)/2 := by
  unfold avg halfAnchor
  rw [Fintype.sum_option]
  change (1/2)*a+(∑ i,(P.w i/2)*f i)=(a+∑ i,P.w i*f i)/2
  have he : (∑ i,(P.w i/2)*f i)=(∑ i,P.w i*f i)/2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _=>by ring
  rw [he]
  ring

end Response.QRS

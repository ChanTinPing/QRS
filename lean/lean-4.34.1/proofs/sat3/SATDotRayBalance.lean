module

public import SATDotRayMoments
@[expose] public section

/-! Updated high-price budget. An exact rational matrix comparison incurs
no BLAS or binary conversion overhead. Rebalance the two signed-tail
penalties without changing either additive tail estimate. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom

theorem signed_rebalance (s t : ℝ) :
    (s+t)*(0.008634*s+0.039045*t) ≤ 0.01875*s^2 + 0.09675*t^2 := by
  nlinarith only [sq_nonneg (20232*s-47679*t),sq_nonneg t]

theorem paid_tails (s t u : ℝ) :
    (s+t)*(0.008634*s+0.039045*t) + 0.095*s^2 +
      0.0002*(s^2+t^2+u^2) ≤ 0.114*s^2 + 0.097*t^2 + 0.00030*u^2 := by
  linarith only [signed_rebalance s t, sq_nonneg s, sq_nonneg t, sq_nonneg u]

theorem additive_charges {cs ct : ℝ} (hs : cs ≤ 0.00000198) (ht : ct ≤ 0.00000355) :
    cs+ct+2*(0.0000152:ℝ)^2 / 0.0002 < 0.0000081 := by
  linarith only [hs,ht]


open Finset

def weight (s : ℕ) : ℝ := ((s:ℝ)+2)*((s:ℝ)+1)

private theorem choose_weight (s h : ℕ) :
    ((s+2).choose (h+2) : ℝ)*weight h = (s.choose h:ℝ)*weight s := by
  have h₁ : ((s:ℝ)+1)*(s.choose h:ℝ) = ((s+1).choose (h+1):ℝ)*((h:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq s h
  have h₂ : ((s:ℝ)+2)*((s+1).choose (h+1):ℝ) =
      ((s+2).choose (h+2):ℝ)*((h:ℝ)+2) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (s+1) (h+1)
  unfold weight
  linear_combination -((h:ℝ)+1)*h₂ - ((s:ℝ)+2)*h₁

private theorem norm_inner (u v c : ℝ) (s r : ℕ) :
    coeff (inner v) u v c (s+2) (r+2) / weight s =
      ∑ h∈range (min s r + 1),bin u s h * bin v r h * (c+u*v)^(h+2) / weight h := by
  rw [inner_bulk (inner_series u v c),div_eq_mul_inv,sum_mul]
  have he : (∑ h∈range (min s r + 1),bin u s h * bin v r h * (c+u*v)^(h+2) / weight h) =
      ∑ h∈range (s+1),bin u s h * bin v r h * (c+u*v)^(h+2) / weight h := by
    apply sum_subset (range_mono (by omega))
    intro h ha hb
    simp only [mem_range] at ha hb
    rw [bin_over (by omega : r<h)]
    ring
  rw [he]
  apply sum_congr rfl
  intro h _
  have hs : 0<weight s := by unfold weight; positivity
  have hh : 0<weight h := by unfold weight; positivity
  rw [← div_eq_mul_inv,div_eq_div_iff hs.ne' hh.ne']
  simp only [bin,Nat.add_sub_add_right]
  linear_combination (u^(s-h) * (c+u*v)^(h+2) * (r.choose h : ℝ) * v^(r-h)) * choose_weight s h

theorem inner_reciprocity (u v c : ℝ) (s r : ℕ) :
    coeff (inner v) u v c (s+2) (r+2) / weight s =
      coeff (inner u) v u c (r+2) (s+2) / weight r := by
  rw [norm_inner,norm_inner,min_comm r s]
  apply sum_congr rfl
  intro h _
  rw [mul_comm (bin v r h),mul_comm v u]

private theorem norm_outer (u v c : ℝ) (t l : ℕ) :
    coeff (bin v) u v c t l =
      ∑ j∈range (min t l + 1),bin u t j * (c+u*v)^j * bin v l j := by
  symm
  unfold coeff expand
  apply sum_subset (range_mono (by omega))
  intro j ha hb
  simp only [mem_range] at ha hb
  rw [bin_over (by omega : l<j)]
  ring

theorem outer_reciprocity (u v c : ℝ) (t l : ℕ) :
    coeff (bin v) u v c t l = coeff (bin u) v u c l t := by
  rw [norm_outer,norm_outer,min_comm l t]
  apply sum_congr rfl
  intro j _
  rw [mul_comm v u]
  ring

#print axioms inner_reciprocity
#print axioms outer_reciprocity
#print axioms paid_tails
#print axioms additive_charges
end Response.SATSign.Middle.NorthFinite.Atom


module

-- Unverified source: two-sided Gram and quartic budgets for sparse marginal differences.
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
@[expose] public section

/-! These finite bounds support a two-sided comparison of independent
C4 scores. The quadratic term keeps the *signed* base Gram matrix.
Only the error matrix is replaced by its entrywise absolute value. -/
namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I]

def twoSideRowMass (E : I→I→ℝ) (u : I) : ℝ := ∑ v,|E u v|
def twoSideTotalMass (E : I→I→ℝ) : ℝ := ∑ u,twoSideRowMass E u
def twoSideGram (E : I→I→ℝ) (u v : I) : ℝ := ∑ w,E u w*E v w
def twoSidePosGram (E : I→I→ℝ) (u v : I) : ℝ := ∑ w,|E u w| * |E v w|

theorem two_side_gram_abs_bound (E : I→I→ℝ) (u v : I) :
    |twoSideGram E u v|≤twoSidePosGram E u v := by
  unfold twoSideGram twoSidePosGram
  simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun w=>E u w*E v w) Finset.univ

theorem two_side_pos_gram_nonneg (E : I→I→ℝ) (u v : I) : 0≤twoSidePosGram E u v :=
  Finset.sum_nonneg fun _ _=>mul_nonneg (abs_nonneg _) (abs_nonneg _)

theorem two_side_pos_gram_row_sum (E : I→I→ℝ) (hSym : ∀ u v,E u v=E v u)
    {R : ℝ} (hR : ∀ u,twoSideRowMass E u≤R) (u : I) :
    (∑ v,twoSidePosGram E u v)≤R*twoSideRowMass E u := by
  unfold twoSidePosGram
  rw [Finset.sum_comm]
  unfold twoSideRowMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  rw [←Finset.mul_sum,mul_comm R]
  have hC : (∑ v,|E v w|)≤R := by
    simp_rw [hSym _ w]
    exact hR w
  exact mul_le_mul_of_nonneg_left hC (abs_nonneg _)

theorem two_side_pos_gram_total_sum (E : I→I→ℝ) (hSym : ∀ u v,E u v=E v u)
    {R : ℝ} (hR : ∀ u,twoSideRowMass E u≤R) :
    (∑ u,∑ v,twoSidePosGram E u v)≤R*twoSideTotalMass E := by
  unfold twoSideTotalMass
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun u _=>two_side_pos_gram_row_sum E hSym hR u)

theorem two_side_pos_gram_diag_bound (E : I→I→ℝ) {δ : ℝ}
    (hδ : ∀ u v,|E u v|≤δ) (u : I) : twoSidePosGram E u u≤δ*twoSideRowMass E u := by
  unfold twoSidePosGram twoSideRowMass
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun v _=>mul_le_mul_of_nonneg_right (hδ u v) (abs_nonneg _))

theorem two_side_pos_gram_support_bound (E : I→I→ℝ) (s : I→I→Bool)
    (hs : ∀ a b,s a b=false→E a b=0)
    {δ d₂ : ℝ} (hδ₀ : 0≤δ) (hδ : ∀ u v,|E u v|≤δ)
    (hD₂ : ∀ u v,u≠v→(((Finset.univ : Finset I).filter
      (fun w=>s u w=true ∧ s v w=true)).card:ℝ)≤d₂)
    (u v : I) (huv : u≠v) : twoSidePosGram E u v≤d₂*δ^2 := by
  let F := (Finset.univ : Finset I).filter (fun w=>s u w=true ∧ s v w=true)
  have hF : twoSidePosGram E u v=∑ w∈F,|E u w| * |E v w| := by
    unfold twoSidePosGram F
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro w _
    cases h₁ : s u w <;> cases h₂ : s v w <;>
      simp [h₁,h₂,hs u w,hs v w]
  rw [hF]
  calc
    _ ≤ ∑ _w∈F,δ^2 := Finset.sum_le_sum (fun w _=>by
      simpa only [sq] using mul_le_mul (hδ u w) (hδ v w) (abs_nonneg _) hδ₀)
    _ = (F.card:ℝ)*δ^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hD₂ u v huv) (sq_nonneg _)

theorem two_side_error_quartic_bound (E : I→I→ℝ) (s : I→I→Bool)
    (hSym : ∀ u v,E u v=E v u) (hs : ∀ a b,s a b=false→E a b=0)
    {R δ d₂ : ℝ} (hR₀ : 0≤R) (hδ₀ : 0≤δ) (hd₂ : 0≤d₂)
    (hR : ∀ u,twoSideRowMass E u≤R) (hδ : ∀ u v,|E u v|≤δ)
    (hD₂ : ∀ u v,u≠v→(((Finset.univ : Finset I).filter
      (fun w=>s u w=true ∧ s v w=true)).card:ℝ)≤d₂) :
    (∑ u,∑ v,(twoSideGram E u v)^2)≤(d₂+1)*δ^2*R*twoSideTotalMass E := by
  classical
  let F := twoSidePosGram E
  let L := twoSideTotalMass E
  have hLow : (∑ u,∑ v,(twoSideGram E u v)^2)≤∑ u,∑ v,(F u v)^2 :=
    Finset.sum_le_sum (fun u _=>Finset.sum_le_sum (fun v _=>by
      have H := pow_le_pow_left₀ (abs_nonneg _) (two_side_gram_abs_bound E u v) 2
      simpa only [sq_abs] using H))
  have hD (u : I) : F u u≤δ*R :=
    (two_side_pos_gram_diag_bound E hδ u).trans (mul_le_mul_of_nonneg_left (hR u) hδ₀)
  have hDsum : (∑ u,F u u)≤δ*L := by
    unfold L twoSideTotalMass
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun u _=>two_side_pos_gram_diag_bound E hδ u)
  have hPt (u v : I) : (F u v)^2≤(d₂*δ^2)*F u v+
      if v=u then (δ*R)*F u u else 0 := by
    by_cases hEq : v=u
    · subst v
      rw [ite_eq_left rfl]
      rw [sq]
      exact (mul_le_mul_of_nonneg_right (hD u) (two_side_pos_gram_nonneg E u u)).trans
        (le_add_of_nonneg_left (mul_nonneg (mul_nonneg hd₂ (sq_nonneg _))
          (two_side_pos_gram_nonneg E u u)))
    · rw [ite_eq_right hEq,add_zero,sq]
      exact mul_le_mul_of_nonneg_right (two_side_pos_gram_support_bound E s hs hδ₀ hδ hD₂ u v (Ne.symm hEq))
        (two_side_pos_gram_nonneg E u v)
  have hMain : (∑ u,∑ v,(F u v)^2)≤
      (d₂*δ^2)*(∑ u,∑ v,F u v)+(δ*R)*(∑ u,F u u) := by
    refine (Finset.sum_le_sum (fun u _=>Finset.sum_le_sum (fun v _=>hPt u v))).trans_eq ?_
    simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.mul_sum]
  refine hLow.trans (hMain.trans ((add_le_add (mul_le_mul_of_nonneg_left
    (two_side_pos_gram_total_sum E hSym hR) (mul_nonneg hd₂ (sq_nonneg _)))
    (mul_le_mul_of_nonneg_left hDsum (mul_nonneg hδ₀ hR₀))).trans_eq ?_))
  unfold L
  ring

theorem two_side_mixed_gram_trace_bound (B E : I→I→ℝ)
    (hSym : ∀ u v,E u v=E v u)
    {R δ a c : ℝ} (_hδ₀ : 0≤δ) (ha₀ : 0≤a) (hc₀ : 0≤c)
    (hR : ∀ u,twoSideRowMass E u≤R) (hδ : ∀ u v,|E u v|≤δ)
    (ha : ∀ u,|twoSideGram B u u|≤a)
    (hc : ∀ u v,u≠v→|twoSideGram B u v|≤c) :
    |∑ u,∑ v,twoSideGram B u v*twoSideGram E u v|≤
      (a*δ+c*R)*twoSideTotalMass E := by
  classical
  let K (u v : I) := twoSideGram B u v*twoSideGram E u v
  let F := twoSidePosGram E
  have hPt (u v : I) : |K u v|≤c*F u v+(if v=u then a*F u u else 0) := by
    unfold K
    rw [abs_mul]
    by_cases he : v=u
    · subst v
      rw [ite_eq_left rfl]
      exact (mul_le_mul (ha u) (two_side_gram_abs_bound E u u) (abs_nonneg _) ha₀).trans
        (le_add_of_nonneg_left (mul_nonneg hc₀ (two_side_pos_gram_nonneg E u u)))
    · rw [ite_eq_right he,add_zero]
      exact mul_le_mul (hc u v (Ne.symm he)) (two_side_gram_abs_bound E u v) (abs_nonneg _) hc₀
  have hAbs : |∑ u,∑ v,K u v|≤∑ u,∑ v,|K u v| :=
    (Finset.abs_sum_le_sum_abs (fun u=>∑ v,K u v) Finset.univ).trans
      (Finset.sum_le_sum (fun u _=>Finset.abs_sum_le_sum_abs (K u) Finset.univ))
  have hD : (∑ u,F u u)≤δ*twoSideTotalMass E := by
    unfold twoSideTotalMass
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun u _=>two_side_pos_gram_diag_bound E hδ u)
  refine hAbs.trans ((Finset.sum_le_sum (fun u _=>Finset.sum_le_sum (fun v _=>hPt u v))).trans ?_)
  have hFold :
      (∑ u,∑ v,(c*F u v+(if v=u then a*F u u else 0))) =
        c*(∑ u,∑ v,F u v)+a*(∑ u,F u u) := by
    simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.mul_sum]
  rw [hFold]
  exact (add_le_add (mul_le_mul_of_nonneg_left (two_side_pos_gram_total_sum E hSym hR) hc₀)
    (mul_le_mul_of_nonneg_left hD ha₀)).trans_eq (by ring)

#print axioms two_side_mixed_gram_trace_bound
#print axioms two_side_error_quartic_bound
end
end JSP960.TrueFourCycle

module

public import CriticalQueryTripleGenealogy
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section

/-!
# One pinned arm saves one geometric factor in the FIFO triple ledger
The bound is uniform over all length cutoffs.  Its hypotheses are positive
pointwise upper bounds on fixed genealogy shapes after paying one mixed
endpoint, not bounds on already averaged or independent test pairs.
-/
namespace JSP960.CriticalQuery.TripleGenealogy
open Finset
noncomputable section

theorem geom_range_le (L : ℕ) (ν : ℝ) (hν : 0 ≤ ν) (hν1 : ν < 1) :
    (∑ l ∈ range L, ν^l) ≤ (1-ν)⁻¹ := by
  rw [← one_div]
  apply (le_div_iff₀ (sub_pos.mpr hν1)).mpr
  rw [geom_sum_mul_neg]
  have hh : 0 ≤ ν^L := pow_nonneg hν _
  linarith

theorem geom_free_legs_le (d L : ℕ) (ν : ℝ) (hν : 0 ≤ ν) (hν1 : ν < 1) :
    (∑ v : Fin d → Fin L, ∏ i, ν^(v i).val) ≤ ((1-ν)⁻¹)^d := by
  classical
  rw [← Fintype.piFinset_univ,
    sum_prod_piFinset (univ : Finset (Fin L)) (fun (_ : Fin d) (l : Fin L) => ν^l.val)]
  simp only [Fin.sum_univ_eq_sum_range,prod_const,card_univ,Fintype.card_fin]
  exact pow_le_pow_left₀ (sum_nonneg (fun i _ => pow_nonneg hν _)) (geom_range_le L ν hν hν1) _

/-- A stratum with d other legs and a linear offset for its one pinned leg.
Tree shape and choice of the mixed leg may vary outside this theorem. -/
theorem pinned_shape_weight (d L : ℕ) (ν A : ℝ) (hν : 0 ≤ ν) (hν1 : ν < 1)
    (hA : 0 ≤ A) (offset : (Fin d → Fin L) → ℤ)
    (w : (Fin d → Fin L) → ℕ → ℝ)
    (hw : ∀ v l, l ∈ (range L).filter (depthBand (offset v)) →
      w v l ≤ A*ν^l*(∏ i, ν^(v i).val)) :
    (∑ v : Fin d → Fin L, ∑ l ∈ (range L).filter (depthBand (offset v)), w v l) ≤
      3*A*((1-ν)⁻¹)^d := by
  classical
  have h1 (v : Fin d → Fin L) :
      (∑ l ∈ (range L).filter (depthBand (offset v)), w v l) ≤
         3*A*(∏ i, ν^(v i).val) := by
    calc
      _ ≤ ∑ l ∈ (range L).filter (depthBand (offset v)), A*ν^l*(∏ i, ν^(v i).val) :=
        sum_le_sum (hw v)
      _ = A*(∑ l ∈ (range L).filter (depthBand (offset v)), ν^l)*(∏ i, ν^(v i).val) := by
        rw [← sum_mul, ← mul_sum]
      _ ≤ _ := by
        have hbound := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pinned_arm_geom_le (range L) (offset v) ν hν hν1.le) hA)
          (show 0 ≤ ∏ i, ν^(v i).val by positivity)
        simpa only [mul_comm A (3:ℝ)] using hbound
  calc
    _ ≤ ∑ v : Fin d → Fin L, 3*A*(∏ i, ν^(v i).val) :=
      sum_le_sum (fun v _ => h1 v)
    _ = 3*A*(∑ v : Fin d → Fin L, ∏ i, ν^(v i).val) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (geom_free_legs_le d L ν hν hν1) (by positivity)

/-- Physical powers for the two relevant root allocations. If the mixed
leg pays A, one-family shapes cost T^4 rather than T^5, and a two-family
split pays T^3 rather than T^4. Tag configurations are summed separately. -/
theorem triple_two_strata_ledger (L : ℕ) (ν A J : ℝ)
    (hν : 0 ≤ ν) (hν1 : ν < 1) (hA : 0 ≤ A) (hJ : 0 ≤ J)
    (offset4 : (Fin 4 → Fin L) → ℤ) (offset3 : (Fin 3 → Fin L) → ℤ)
    (w4 : (Fin 4 → Fin L) → ℕ → ℝ) (w3 : (Fin 3 → Fin L) → ℕ → ℝ)
    (hw4 : ∀ v l, l ∈ (range L).filter (depthBand (offset4 v)) →
      w4 v l ≤ A*ν^l*(∏ i, ν^(v i).val))
    (hw3 : ∀ v l, l ∈ (range L).filter (depthBand (offset3 v)) →
      w3 v l ≤ A*ν^l*(∏ i, ν^(v i).val)) :
    J*(∑ v : Fin 4 → Fin L, ∑ l ∈ (range L).filter (depthBand (offset4 v)), w4 v l) +
      J^2*(∑ v : Fin 3 → Fin L, ∑ l ∈ (range L).filter (depthBand (offset3 v)), w3 v l) ≤
      3*A*(J*((1-ν)⁻¹)^4+J^2*((1-ν)⁻¹)^3) := by
  have h4 := mul_le_mul_of_nonneg_left (pinned_shape_weight 4 L ν A hν hν1 hA offset4 w4 hw4) hJ
  have h3 := mul_le_mul_of_nonneg_left (pinned_shape_weight 3 L ν A hν hν1 hA offset3 w3 hw3)
    (sq_nonneg J)
  exact (add_le_add h4 h3).trans_eq (by ring)

#print axioms pinned_shape_weight
#print axioms triple_two_strata_ledger
end
end JSP960.CriticalQuery.TripleGenealogy


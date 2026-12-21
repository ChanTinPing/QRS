module

public import ZigzagMarkCubic
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section

/-! The two-point random vertex marks and the second-order exponential
moment of the local term in the high-side pair field. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

def vertexMark (r : ℝ) (b : Bool) : ℝ := if b then r else -r⁻¹

def vertexMarkMass (r : ℝ) (b : Bool) : ℝ := if b then 1/(1+r^2) else r^2/(1+r^2)

def pairMarkMass (r : ℝ) (b : Bool × Bool) : ℝ := vertexMarkMass r b.1*vertexMarkMass r b.2

def localMark (r z s : ℝ) (b : Bool × Bool) : ℝ :=
  z*(vertexMark r b.1+vertexMark r b.2)+s*vertexMark r b.1*vertexMark r b.2

theorem vertexMarkMass_pos {r : ℝ} (hr : 0 < r) (b : Bool) : 0 < vertexMarkMass r b := by
  cases b <;> simp only [vertexMarkMass,ite_true,ite_false,Bool.false_eq_true] <;> positivity

theorem pairMarkMass_pos {r : ℝ} (hr : 0 < r) (b : Bool × Bool) : 0 < pairMarkMass r b :=
  mul_pos (vertexMarkMass_pos hr _) (vertexMarkMass_pos hr _)

theorem pairMarkMass_total (r : ℝ) : ∑ b : Bool × Bool, pairMarkMass r b = 1 := by
  have hr : 1+r^2 ≠ 0 := by positivity
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,pairMarkMass,vertexMarkMass,ite_true,ite_false,Bool.false_eq_true]
  field_simp [hr]

theorem localMark_centered {r : ℝ} (hr : 0 < r) (z s : ℝ) : markMean (pairMarkMass r) (localMark r z s) = 0 := by
  have h : 1+r^2 ≠ 0 := by positivity
  simp only [markMean,Fintype.sum_prod_type,Fintype.sum_bool,pairMarkMass,vertexMarkMass,localMark,vertexMark,
    ite_true,ite_false,Bool.false_eq_true]
  field_simp [hr.ne',h]
  ring

theorem localMark_variance {r : ℝ} (hr : 0 < r) (z s : ℝ) :
    markMean (pairMarkMass r) (fun b => (localMark r z s b)^2) = 2*z^2+s^2 := by
  have h : 1+r^2 ≠ 0 := by positivity
  simp only [markMean,Fintype.sum_prod_type,Fintype.sum_bool,pairMarkMass,vertexMarkMass,localMark,vertexMark,
    ite_true,ite_false,Bool.false_eq_true]
  field_simp [hr.ne',h]
  ring

theorem localMark_abs_le {r : ℝ} (hr : 1 ≤ r) (z s : ℝ) (b : Bool × Bool) :
    |localMark r z s b| ≤ 2 * |z| * r + |s| * r^2 := by
  have pos : 0 < r := zero_lt_one.trans_le hr
  have bound (b : Bool) : |vertexMark r b| ≤ r := by
    cases b
    · simp only [vertexMark,Bool.false_eq_true,ite_false,abs_neg,abs_of_nonneg (inv_nonneg.mpr pos.le)]
      exact (inv_le_one_of_one_le₀ hr).trans hr
    · simp only [vertexMark,ite_true,abs_of_nonneg pos.le,le_refl]
  unfold localMark
  refine (abs_add_le ..).trans ?_
  simp only [abs_mul]
  have h₀ : |z| * |vertexMark r b.1+vertexMark r b.2| ≤ |z| * (r+r) :=
    mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add (bound _) (bound _))) (abs_nonneg _)
  have h₁ : |s| * |vertexMark r b.1| * |vertexMark r b.2| ≤ |s| * r*r :=
    mul_le_mul (mul_le_mul_of_nonneg_left (bound _) (abs_nonneg _)) (bound _) (abs_nonneg _) (by positivity)
  exact (add_le_add h₀ h₁).trans_eq (by ring)

def localLogBudget (r z s : ℝ) : ℝ := 2 * |z| * r + |s| * r^2

def localPartitionFactor (r z s : ℝ) : ℝ := markMean (pairMarkMass r) (fun b => exp (localMark r z s b))

theorem localPartitionFactor_pos {r : ℝ} (hr : 0 < r) (z s : ℝ) : 0 < localPartitionFactor r z s := by
  unfold localPartitionFactor markMean
  exact sum_pos (fun b _ => mul_pos (pairMarkMass_pos hr b) (exp_pos _))
    (univ_nonempty_iff.mpr ⟨(false,false)⟩)

theorem localPartitionFactor_error {r : ℝ} (hr : 1 ≤ r) (z s : ℝ) (small : localLogBudget r z s ≤ 1) :
    |log (localPartitionFactor r z s)-(z^2+s^2/2)| ≤ 4*(localLogBudget r z s)^3 := by
  have hp := zero_lt_one.trans_le hr
  have nn : 0 ≤ localLogBudget r z s := by unfold localLogBudget; positivity
  have h := mark_log_second (pairMarkMass r) (localMark r z s) nn small (fun b => (pairMarkMass_pos hp b).le)
    (pairMarkMass_total r) (localMark_centered hp z s) (localMark_abs_le hr z s)
  rw [localMark_variance hp] at h
  rw [show z^2+s^2/2 = (2*z^2+s^2)/2 by ring]
  exact h

theorem localPartition_product_error {V : Type*} [Fintype V] {r : ℝ}
    (hr : 1 ≤ r) (z : V → ℝ) (s : ℝ) (small : ∀ v, localLogBudget r (z v) s ≤ 1) :
    |log (∏ v, localPartitionFactor r (z v) s)-(∑ v, ((z v)^2+s^2/2))| ≤
      4*∑ v, (localLogBudget r (z v) s)^3 := by
  rw [log_prod (fun v _ => (localPartitionFactor_pos (zero_lt_one.trans_le hr) (z v) s).ne'),
    ← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => localPartitionFactor_error hr _ _ (small v))

end Response.Zigzag.Replica.FibreRepair

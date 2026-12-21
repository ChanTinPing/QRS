module

public import SATReverseDecisionOracle
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


variable {A : Type} [MeasurableSpace A]

theorem unit_power {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (n : ℕ) :
    |x^n-y^n| ≤ (n:ℝ)*|x-y| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := abs_add_le (x^n*(x-y)) (y*(x^n-y^n))
    rw [show x^n*(x-y)+y*(x^n-y^n)=x^(n+1)-y^(n+1) by ring,abs_mul,abs_mul,
      abs_of_nonneg (pow_nonneg hx.1 n),abs_of_nonneg hy.1] at h
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*|x-y|)]
    exact h.trans (add_le_add (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hx.1 hx.2))
      ((mul_le_of_le_one_left (abs_nonneg _) hy.2).trans ih))

def display (n j : ℕ) (x y : UnitInterval) (R : Bool→Bool→Measure A) :=
  scoreTop n x y R * (x.val*y.val)^j

variable (R : Bool→Bool→Measure A) [∀ i j,IsProbabilityMeasure (R i j)]

theorem display_gap (n j : ℕ) (x y x' y' : UnitInterval) :
    |display n j x y R-display n j x' y' R| ≤
      ((j:ℝ)+2)*(n+1:ℝ)*(|x.val-x'.val|+|y.val-y'.val|) := by
  let a := scoreTop n x y R
  let b := scoreTop n x' y' R
  let c := (x.val*y.val)^j
  let e := (x'.val*y'.val)^j
  have hx := mul_unitInterval x.property y.property
  have hx' := mul_unitInterval x'.property y'.property
  have h := abs_add_le (a*(c-e)) (e*(a-b))
  rw [show a*(c-e)+e*(a-b)=a*c-b*e by ring,abs_mul,abs_mul,
    abs_of_nonneg (show 0 ≤ e from pow_nonneg hx'.1 _)] at h
  refine h.trans ((add_le_add (mul_le_mul (scoreTop_abs R n x y)
    ((unit_power hx hx' j).trans (mul_le_mul_of_nonneg_left
      (mul_unitInterval_gap x.property y.property x'.property) (Nat.cast_nonneg j)))
    (abs_nonneg _) (by positivity))
    ((mul_le_of_le_one_left (abs_nonneg (a-b)) (show e ≤ 1 from pow_le_one₀ hx'.1 hx'.2)).trans
      (scoreTop_gap R n x y x' y'))).trans_eq ?_)
  ring

#print axioms display_gap
end Response.SATModel.ReverseReport.Cavity

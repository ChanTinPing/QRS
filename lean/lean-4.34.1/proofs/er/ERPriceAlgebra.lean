module

public import ERPriceProduct
@[expose] public section

/-! Two product identities for independent observations. Neither
identity needs strict positivity of any observed likelihood. -/
noncomputable section
namespace Response.ERLower.Information
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph ReportFixed
open scoped Classical Topology

variable {I : Type} [LinearOrder I]

theorem cash_factor (s : Finset I) (f : I → ℝ) :
    cash (∏ i ∈ s, f i) =
      ∑ i ∈ s, ∏ j ∈ s, if j=i then cash (f j) else f j := by
  induction s using Finset.induction_on with
  | empty => simp [cash]
  | @insert k s hk ih =>
    rw [prod_insert hk,cash_mul,ih,sum_insert hk,prod_insert hk,ite_eq_left (rfl : k = k),mul_sum]
    congr 1
    · congr 1
      exact prod_congr rfl fun j hj => (ite_eq_right (show j ≠ k by
        intro e; exact hk (e ▸ hj))).symm
    · apply sum_congr rfl
      intro i hi
      rw [prod_insert hk,ite_eq_right (show k ≠ i by intro e; exact hk (e.symm ▸ hi))]

def shifted (i j : I) (f g : I → ℝ) :=
  if j < i then f j else if j=i then f j-g j else g j

theorem difference_factor (s : Finset I) (f g : I → ℝ) :
    (∏ i ∈ s, f i) - (∏ i ∈ s, g i) =
      ∑ i ∈ s, ∏ j ∈ s, shifted i j f g := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | @insert k s lt ih =>
    have hk : k ∉ s := fun h => (lt k h).false
    rw [prod_insert hk,prod_insert hk,sum_insert hk,prod_insert hk]
    have head : shifted k k f g = f k-g k := by simp [shifted]
    have tail : (∏ j ∈ s, shifted k j f g) = ∏ j ∈ s, g j :=
      prod_congr rfl fun j hj => by simp [shifted,(lt j hj).not_gt,(lt j hj).ne']
    rw [head,tail]
    have rest : (∑ i ∈ s, ∏ j ∈ insert k s, shifted i j f g) =
        f k * (∑ i ∈ s, ∏ j ∈ s, shifted i j f g) := by
      rw [mul_sum]
      exact sum_congr rfl fun i hi => by rw [prod_insert hk]; simp [shifted,lt i hi]
    rw [rest,← ih]
    ring

end Response.ERLower.Information

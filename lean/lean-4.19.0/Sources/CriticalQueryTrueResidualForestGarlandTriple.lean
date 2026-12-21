module

public import CriticalQueryTrueResidualForestLinkPositive
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {V : Type*} [Fintype V]

/-- The ordered three-label count is symmetric. Conditioning on its
first label, a lower-link negative covariance gives the squared
upper-link bound, with exactly the row-marginal normalization. -/
theorem forest_garland_triple_squared_bound
    (T : V→V→V→ℝ) (hCycle : ∀ x y z,T x y z=T y z x)
    (p : V→ℝ) (P : V→V→ℝ) (hPair : ∀ x y,∑ z,T x y z=p x*P x y)
    (g : V→ℝ)
    (hCond : ∀ x,(∑ y,∑ z,T x y z*g y*g z)≤p x*(forestLinkApply P g x)^2) :
    (∑ x,p x*g x*forestLinkApply P g x)≤∑ x,p x*(forestLinkApply P g x)^2 := by
  have h := sum_le_sum (s:=univ) (fun x _=>hCond x)
  refine Eq.trans_le ?_ h
  calc
    _ = ∑ x,∑ y,(p x*P x y)*g x*g y := by
      apply sum_congr rfl
      intro x _
      unfold forestLinkApply
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      ring
    _ = ∑ x,∑ y,∑ z,T x y z*g x*g y := by
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      rw [←sum_mul,←sum_mul,hPair]
    _ = ∑ x,∑ y,∑ z,T x y z*g y*g z := by
      have hEq : (∑ x,∑ y,∑ z,T x y z*g y*g z)=
          ∑ y,∑ z,∑ x,T x y z*g y*g z := by
        rw [sum_comm]
        exact sum_congr rfl (fun _ _=>sum_comm)
      rw [hEq]
      exact sum_congr rfl (fun x _=>sum_congr rfl (fun y _=>sum_congr rfl (fun z _=>by rw [hCycle z x y])))
end
end JSP960.CriticalQuery.Predictable

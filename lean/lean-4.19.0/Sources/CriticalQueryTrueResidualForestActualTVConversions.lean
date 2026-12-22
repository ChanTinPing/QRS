module

public import CriticalQueryExactMarkTV
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {A : Type*} [Fintype A]

theorem halfMassL1_le_of_eventTV (P Q : FiniteLaw A) (ε : ℝ)
    (h : EventTVBound P.mass Q.mass ε) : halfMassL1 P Q≤ε := by
  classical
  let d := fun a=>P.mass a-Q.mass a
  let S := univ.filter (fun a=>0≤d a)
  have hS (a : A) : a∈S↔0≤d a := by simp [S]
  have ht : ∑ a,d a=0 := by unfold d; rw [sum_sub_distrib,P.total,Q.total,sub_self]
  have hnorm (a : A) : |d a|=2*(if a∈S then d a else 0)-d a := by
    by_cases ha : a∈S
    · rw [ite_eq_left ha,abs_of_nonneg ((hS a).mp ha)]
      ring
    · rw [ite_eq_right ha,abs_of_neg (lt_of_not_ge (fun h=>ha ((hS a).mpr h)))]
      ring
  have H : (∑ a,|d a|)=2*(∑ a∈S,d a) := by
    simp_rw [hnorm]
    rw [sum_sub_distrib,ht,sub_zero,←mul_sum,←sum_filter]
    simp
  have hp : 0≤∑ a∈S,d a := sum_nonneg (fun a ha=>(hS a).mp ha)
  have hh := h S
  rw [←sum_sub_distrib] at hh
  change |∑ a∈S,d a|≤ε at hh
  rw [abs_of_nonneg hp] at hh
  unfold halfMassL1
  change (∑ a,|d a|)/2≤ε
  rw [H]
  linarith only [hh]

#print axioms halfMassL1_le_of_eventTV
end
end JSP960.CriticalQuery.Predictable

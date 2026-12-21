module

public import TrueFourCycleIndependentOffShortPortMultiplicity
public import TrueFourCycleIndependentOffShortDecoratedTrunkPower
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped Classical BigOperators
noncomputable section

/-- The complete finite unrestricted roster differs from the kept
roster by exactly the rejected terms, not a second sum over its image. -/
theorem off_short_port_sum_completion {I : Type*} [DecidableEq I]
    (A : Finset I) (good : I → Prop) [DecidablePred good]
    (a b mass : I → ℝ) (η : ℝ)
    (h : ∀ i ∈ A, good i → |a i-b i| ≤ η*mass i) :
    |(∑ i ∈ A.filter good,a i)-(∑ i∈A,b i)| ≤
      η*(∑ i∈A.filter good,mass i) + ∑ i∈A.filter (fun i=>¬good i),|b i| := by
  have hSplit : (∑ i∈A.filter good,b i)+(∑ i∈A.filter (fun i=>¬good i),b i) =
      ∑ i∈A,b i := Finset.sum_filter_add_sum_filter_not A good b
  rw [←hSplit]
  rw [sub_add_eq_sub_sub,←Finset.sum_sub_distrib]
  refine (abs_sub _ _).trans (add_le_add ?_ (Finset.abs_sum_le_sum_abs _ _))
  calc
    _ ≤ ∑ i∈A.filter good, |a i-b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i∈A.filter good, η*mass i :=
      Finset.sum_le_sum fun i hi=>h i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    _ = _ := (Finset.mul_sum ..).symm

/-- Aggregate the bound over ports without assuming unique pivots. -/
theorem off_short_all_ports_completion {P I : Type*} [DecidableEq I]
    (R : Finset P) (A : P → Finset I) (good : P → I → Prop)
    (a b mass : P → I → ℝ) (η : ℝ)
    (h : ∀ p∈R,∀ i∈A p, good p i → |a p i-b p i| ≤ η*mass p i) :
    |(∑ p∈R,∑ i∈(A p).filter (good p),a p i)-
      (∑ p∈R,∑ i∈A p,b p i)| ≤
      η*(∑ p∈R,∑ i∈(A p).filter (good p),mass p i)+
      ∑ p∈R,∑ i∈(A p).filter (fun i=>¬good p i),|b p i| := by
  classical
  rw [←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p hp=>off_short_port_sum_completion
    (A p) (good p) (a p) (b p) (mass p) η (h p hp)

end
end JSP960.TrueFourCycle

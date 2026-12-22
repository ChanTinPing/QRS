module

public import CriticalQueryActualLateNativeStopWeights
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable
noncomputable section
variable {A : Type*} [Fintype A]

theorem native_stop_mean_partition (P : FiniteLaw A) (stop : A→Option ℕ)
    (n : ℕ) (hstop : ∀ x j,stop x=some j→j≤n) (f : A→ℝ) :
    pathMean P f=
      pathMean P (fun x=>if stop x=none then f x else 0)+
        ∑ j∈range (n+1),pathMean P (fun x=>if stop x=some j then f x else 0) := by
  classical
  unfold pathMean
  rw [sum_comm (s:=range _) (t:=univ),←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [←mul_sum,←mul_add]
  apply congrArg (fun y=>P.mass x*y)
  cases h : stop x with
  | none => simp [h]
  | some j =>
    have hj : j∈range (n+1) := mem_range.mpr (Nat.lt_succ_of_le (hstop x j h))
    simp [h,Finset.sum_ite_eq,hj]

theorem native_path_mean_abs_bound_by_cost (P : FiniteLaw A) (f g : A→ℝ)
    (h : ∀ x,0<P.mass x→|f x|≤g x) :
    |pathMean P f|≤pathMean P g := by
  unfold pathMean
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro x _
  rw [abs_mul,abs_of_nonneg (P.nonneg x)]
  by_cases hh : 0<P.mass x
  · exact mul_le_mul_of_nonneg_left (h x hh) hh.le
  · simp only [le_antisymm (not_lt.mp hh) (P.nonneg x),zero_mul,le_refl]

theorem native_partition_total_variation_charge (P : FiniteLaw A) (stop : A→Option ℕ)
    (n : ℕ) (hstop : ∀ x j,stop x=some j→j≤n) (f : A→ℝ)
    (B : ℕ→ℝ)
    (hmiss : ∀ x,0<P.mass x→stop x=none→|f x|≤1)
    (hb : ∀ j≤n,|pathMean P (fun x=>if stop x=some j then f x else 0)|≤B j) :
    |pathMean P f|≤probability P (fun x=>stop x=none)+∑ j∈range (n+1),B j := by
  classical
  rw [native_stop_mean_partition P stop n hstop f]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [probability_eq_pathMean_indicator]
    exact native_path_mean_abs_bound_by_cost P _ _
      (fun x hx=>by by_cases he : stop x=none <;> simp only [he,ite_true,ite_false,abs_zero,le_refl,hmiss x hx])
  · exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j hj=>hb j (Nat.le_of_lt_succ (mem_range.mp hj))))

#print axioms native_partition_total_variation_charge
end
end JSP960.CriticalQuery.FixedSample

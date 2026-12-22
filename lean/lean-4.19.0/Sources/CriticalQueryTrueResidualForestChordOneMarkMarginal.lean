module

public import CriticalQueryTrueResidualForestChordSingleMarginalIntegral
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V X : Type*} [DecidableEq V]

theorem forest_chart_one_mark_integral (C : ForestMarkedChart V X) (H : Finset X)
    (S : Finset V) (r : V→ℕ) (hC : C.Valid H S r)
    (p : Option X) (hp : p.elim True (·∈H)) (μ : V→X→ℝ)
    (hμ : C.Marginals H S p μ) (i : V) (hi : i∈S) (Q : X→ℝ)
    (L : List V) (hL : L.Nodup) (hS : L.toFinset=S) (f : V→X) (hf : ∀ j,f j∈H) :
    forestChartIntegrate H L (forestChartWeighted C S p (fun g=>Q (g i))) f =
      ∑ y∈H,Q y*μ i y := by
  classical
  obtain ⟨J,hJ,hSJ,hTest⟩:=forest_chart_pin_marginal C H S r hC p hp μ hμ i hi Q
  have hN : (J++[i]).Nodup := List.nodup_append.mpr ⟨hJ,by simp,by
    intro j hj k hj' hjk
    subst k
    have he : j=i := List.mem_singleton.mp hj'
    subst j
    have hh : i∈J.toFinset := List.mem_toFinset.mpr hj
    rw [hSJ] at hh
    exact (mem_erase.mp hh).1 rfl⟩
  have hSet : (J++[i]).toFinset=S := by
    simp only [List.toFinset_append,hSJ,List.toFinset_cons,List.toFinset_nil]
    ext j
    by_cases hj : j=i <;> simp [hj,hi]
  rw [forest_chart_integrate_perm H L (J++[i])
    (List.perm_of_nodup_nodup_toFinset_eq hL hN (hS.trans hSet.symm)),
    forest_chart_integrate_append,forestChartIntegrate,forestChartIntegrate]
  apply sum_congr rfl
  intro y hy
  rw [hTest _ (by
    intro j
    by_cases h : j=i
    · subst j; simpa using hy
    · rw [Function.update_of_ne h]; exact hf j),Function.update_self]

theorem forest_chart_integrate_finset_sum {I : Type*} (H : Finset X) (L : List V)
    (W : Finset I) (Q : I→(V→X)→ℝ) (f : V→X) :
    forestChartIntegrate H L (fun g=>∑ i∈W,Q i g) f =
      ∑ i∈W,forestChartIntegrate H L (Q i) f := by
  induction L generalizing Q with
  | nil => rfl
  | cons v L ih =>
    simp only [forestChartIntegrate]
    have he : (fun g=>∑ z∈H,∑ i∈W,Q i (Function.update g v z)) =
        (fun g=>∑ i∈W,∑ z∈H,Q i (Function.update g v z)) := by
      funext g
      exact sum_comm
    rw [he,ih]
end
end JSP960.CriticalQuery.FixedSample

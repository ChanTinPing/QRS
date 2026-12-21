module

public import CriticalQueryTrueResidualForestChordCrossSchedule
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {V X : Type*} [DecidableEq V]

private theorem forest_chart_integrate_mono (H : Finset X) (L : List V)
    (A B : (V→X)→ℝ) (h : ∀ f,(∀ i,f i∈H) → A f≤B f)
    (f : V→X) (hf : ∀ i,f i∈H) :
    forestChartIntegrate H L A f≤forestChartIntegrate H L B f := by
  induction L generalizing A B with
  | nil => exact h f hf
  | cons i L ih =>
    rw [forestChartIntegrate,forestChartIntegrate]
    apply ih _ _
    intro g hg
    apply sum_le_sum
    intro x hx
    apply h
    intro j
    by_cases hj : j=i
    · subst j; simpa using hx
    · rw [Function.update_of_ne hj]
      exact hg j

private theorem list_prod_nonneg (L : List ℝ) (h : ∀ x∈L,0≤x) : 0≤L.prod := by
  induction L with
  | nil => simp
  | cons x L ih =>
    exact mul_nonneg (h x List.mem_cons_self) (ih (fun z hz=>h z (List.mem_cons_of_mem _ hz)))

/-- Eliminate the last read first. All earlier factors are unchanged by
updating the current position, and each selected row may depend on every
earlier read. -/
theorem forest_chart_ordered_product_bound (H : Finset X)
    (F : V→(V→X)→ℝ) (b : V→ℝ)
    (hF : ∀ i f,(∀ a,f a∈H) → 0≤F i f)
    (hB : ∀ i,0≤b i)
    (hRow : ∀ i f,(∀ a,f a∈H) → ∑ x∈H,F i (Function.update f i x)≤b i)
    (L : List V)
    (hDep : L.Pairwise (fun i j=>∀ f x,F j (Function.update f i x)=F j f))
    (f : V→X) (hf : ∀ i,f i∈H) :
    forestChartIntegrate H L (fun g=>(L.map (fun i=>F i g)).prod) f ≤
      (L.map b).prod := by
  induction L with
  | nil => simp [forestChartIntegrate]
  | cons i L ih =>
    have hD := List.pairwise_cons.mp hDep
    have hEq (g : V→X) (z : X) :
        (L.map (fun j=>F j (Function.update g i z))).prod=
          (L.map (fun j=>F j g)).prod := by
      congr 1
      exact List.map_congr_left (fun j hj=>hD.1 j hj g z)
    have hPt (g : V→X) (hg : ∀ j,g j∈H) :
        (∑ z∈H,((i::L).map (fun j=>F j (Function.update g i z))).prod) ≤
          b i*(L.map (fun j=>F j g)).prod := by
      simp only [List.map_cons,List.prod_cons,hEq,←sum_mul]
      exact mul_le_mul_of_nonneg_right (hRow i g hg) (list_prod_nonneg _ (by
        intro t ht
        obtain ⟨j,_,rfl⟩:=List.mem_map.mp ht
        exact hF j g hg))
    rw [forestChartIntegrate,List.map_cons,List.prod_cons]
    have hh := forest_chart_integrate_mono H L _ _ hPt f hf
    refine hh.trans ?_
    rw [show (fun g=>b i*(L.map (fun j=>F j g)).prod) =
      (fun g=>(L.map (fun j=>F j g)).prod*b i) from by funext g; ring,
      forest_chart_integrate_mul_right H L _ (fun _=>b i) (by simp)]
    rw [mul_comm _ (b i)]
    exact mul_le_mul_of_nonneg_left (ih hD.2) (hB i)
end
end JSP960.CriticalQuery.FixedSample

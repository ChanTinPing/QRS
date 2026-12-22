module

public import CriticalQueryTrueResidualForestChordPieceOrder
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V X : Type*} [DecidableEq V]

def forestChordGuard (C : ForestMarkedChart V X) (G : SimpleGraph X)
    (a : V→Option V) (f : V→X) (i : V) : Prop :=
  (a i).elim True (fun v=>forestLaterClean G ((C.parent i).map f) (f v) (f i))

/-- The event may require more than the selected clean tests. Dropping
the other requirements bounds its mass by the selected row product. -/
theorem forest_chord_event_integral_le_guarded
    (C : ForestMarkedChart V X) (H : Finset X) (G : SimpleGraph X)
    (L : List V) (a : V→Option V) (Q : (V→X)→ℝ)
    (hQ : ∀ f,(∀ i,f i∈H) → Q f≤1)
    (hEvent : ∀ f,(∀ i,f i∈H) → Q f≠0 → ∀ i∈L,forestChordGuard C G a f i)
    (hNonneg : ∀ f,(∀ i,f i∈H) → ∀ i∈L,0≤C.factor none f i)
    (f : V→X) (hf : ∀ i,f i∈H) :
    forestChartIntegrate H L (fun g=>Q g*(L.map (fun i=>C.factor none g i)).prod) f ≤
      forestChartIntegrate H L (fun g=>(L.map (fun i=>forestChordGuardedFactor C G a g i)).prod) f := by
  classical
  have hPt (g : V→X) (hg : ∀ i,g i∈H) :
      Q g*(L.map (fun i=>C.factor none g i)).prod ≤
        (L.map (fun i=>forestChordGuardedFactor C G a g i)).prod := by
    have hPN {K : List V} (h : ∀ i∈K,0≤C.factor none g i) :
        0≤(K.map (fun i=>C.factor none g i)).prod := by
      induction K with
      | nil => simp
      | cons i K ih =>
        exact mul_nonneg (h i List.mem_cons_self) (ih (fun j hj=>h j (List.mem_cons_of_mem _ hj)))
    have hPG {K : List V} (h : ∀ i∈K,0≤C.factor none g i) :
        0≤(K.map (fun i=>forestChordGuardedFactor C G a g i)).prod := by
      induction K with
      | nil => simp
      | cons i K ih =>
        apply mul_nonneg _ (ih (fun j hj=>h j (List.mem_cons_of_mem _ hj)))
        change 0≤forestChordGuardedFactor C G a g i
        unfold forestChordGuardedFactor
        split
        · exact h i List.mem_cons_self
        · exact le_rfl
    by_cases h0 : Q g=0
    · simpa [h0] using hPG (hNonneg g hg)
    · have he : L.map (fun i=>forestChordGuardedFactor C G a g i)=
          L.map (fun i=>C.factor none g i) := by
        apply List.map_congr_left
        intro i hi
        unfold forestChordGuardedFactor
        exact ite_eq_left (hEvent g hg h0 i hi)
      rw [he]
      exact mul_le_of_le_one_left (hPN (hNonneg g hg)) (hQ g hg)
  have hIntegrate (K : List V) (A B : (V→X)→ℝ)
      (hh : ∀ g,(∀ i,g i∈H) → A g≤B g) :
      forestChartIntegrate H K A f≤forestChartIntegrate H K B f := by
    induction K generalizing A B with
    | nil => exact hh f hf
    | cons i K ih =>
      rw [forestChartIntegrate,forestChartIntegrate]
      apply ih _ _
      intro g hg
      apply sum_le_sum
      intro x hx
      apply hh
      intro j
      by_cases hj : j=i
      · subst j; simpa using hx
      · rw [Function.update_of_ne hj]
        exact hg j
  exact hIntegrate L _ _ hPt

end
end JSP960.CriticalQuery.FixedSample

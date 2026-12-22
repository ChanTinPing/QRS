module

public import CriticalQueryTrueResidualForestChordWitnessSum
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V X : Type*} [Fintype V] [Fintype X] [DecidableEq V] [DecidableEq X]

def forestChartCompletions (H : Finset X) (L : List V) (f : V→X) : Finset (V→X) :=
  univ.filter (fun g=>∀ i,if i∈L then g i∈H else g i=f i)

theorem forest_chart_completions_mem (H : Finset X) (L : List V) (f g : V→X) :
    g∈forestChartCompletions H L f ↔ ∀ i,if i∈L then g i∈H else g i=f i := by
  simp [forestChartCompletions]

/-- A list without repeats integrates exactly over the Cartesian
completion set. The proof does not require distinct image labels. -/
theorem forest_chart_integrate_eq_sum (H : Finset X) (L : List V)
    (hL : L.Nodup) (Q : (V→X)→ℝ) (f : V→X) :
    forestChartIntegrate H L Q f =
      ∑ g∈forestChartCompletions H L f,Q g := by
  classical
  induction L generalizing Q with
  | nil =>
    have hS : forestChartCompletions H [] f={f} := by
      ext g
      simp only [forest_chart_completions_mem,List.not_mem_nil,ite_false,mem_singleton]
      exact ⟨funext,fun h=>congrFun h⟩
    simp [forestChartIntegrate,hS]
  | cons i L ih =>
    obtain ⟨hi,hNd⟩:=List.nodup_cons.mp hL
    rw [forestChartIntegrate,ih hNd]
    rw [←sum_product (s:=forestChartCompletions H L f) (t:=H) (f:=fun p=>Q (Function.update p.1 i p.2))]
    apply sum_bij (fun p _=>Function.update p.1 i p.2)
    · intro p hp
      obtain ⟨hp1,hp2⟩:=mem_product.mp hp
      rw [forest_chart_completions_mem] at hp1 ⊢
      intro j
      by_cases hj : j=i
      · subst j; simpa using hp2
      · simp only [List.mem_cons,hj,false_or,Function.update_of_ne hj]
        exact hp1 j
    · intro p hp q hq he
      obtain ⟨hp1,hp2⟩:=mem_product.mp hp
      obtain ⟨hq1,hq2⟩:=mem_product.mp hq
      rw [forest_chart_completions_mem] at hp1 hq1
      apply Prod.ext
      · funext j
        by_cases hj : j=i
        · subst j
          have h := hp1 i
          have h' := hq1 i
          simp [hi] at h h'
          exact h.trans h'.symm
        · simpa [Function.update_of_ne hj] using congrFun he j
      · simpa using congrFun he i
    · intro g hg
      rw [forest_chart_completions_mem] at hg
      refine ⟨(Function.update g i (f i),g i),mem_product.mpr ⟨?_,by simpa using hg i⟩,?_⟩
      rw [forest_chart_completions_mem]
      · intro j
        by_cases hj : j=i
        · subst j; simp [hi]
        · simpa [List.mem_cons,hj,Function.update_of_ne hj] using hg j
      · funext j
        by_cases hj : j=i
        · subst j; simp
        · simp [Function.update_of_ne hj]
    · intro p hp
      rfl
end
end JSP960.CriticalQuery.FixedSample

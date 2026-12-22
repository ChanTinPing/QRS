module

public import CriticalQueryTrueResidualForestChordExpandedFactors
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V X : Type*} [DecidableEq V]

theorem forest_chart_integrate_perm (H : Finset X) (J K : List V)
    (h : J.Perm K) (Q : (V→X)→ℝ) (f : V→X) :
    forestChartIntegrate H J Q f=forestChartIntegrate H K Q f := by
  induction h generalizing Q with
  | nil => rfl
  | cons i h ih => rw [forestChartIntegrate,forestChartIntegrate,ih]
  | @swap i j L =>
    by_cases he : i=j
    · subst j; rfl
    · simp only [forestChartIntegrate]
      congr 1
      funext g
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro y hy
      rw [Function.update_comm he]
  | trans _ _ ih₁ ih₂ => rw [ih₁,ih₂]

theorem forest_expansion_roster_perm_core (C : ForestMarkedChart V X)
    (J : Finset V) (w : V→List V) (B : List V) :
    (B.flatMap (forestCutExpandedWord C J w)).Perm
      ((B.flatMap (forestCutExpansionSlots C J w))++B) := by
  induction B with
  | nil => exact List.Perm.nil
  | cons i B ih =>
    simp only [List.flatMap_cons,forestCutExpandedWord]
    apply (((List.reverse_perm (forestCutExpansionSlots C J w i)).append_right [i]).append ih).trans
    have hswap : ([i] ++ B.flatMap (forestCutExpansionSlots C J w)).Perm
        (B.flatMap (forestCutExpansionSlots C J w) ++ [i]) := List.perm_append_comm
    simpa only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using
      (hswap.append_right B).append_left (forestCutExpansionSlots C J w i)

/-- Exact equality of the expanded physical joint integral and the old cut
chart integral, for arbitrary tests supported at the retained marks. -/
theorem forest_full_expand_integral (A C : ForestMarkedChart V X) (H : Finset X)
    (T J : Finset V) (w : V→List V) (hTrace : A.Traces C H T w)
    (rank : V→ℕ) (hC : C.Valid H T rank) (μ : V→X→ℝ)
    (B : List V) (hB : B.Nodup) (hBset : B.toFinset=T)
    (Q : (V→X)→ℝ) (hQ : ∀ f g,(∀ j∈T,f j=g j) → Q f=Q g) (f : V→X) :
    let E := B.flatMap (forestCutExpandedWord C J w)
    forestChartIntegrate H E
      (fun g=>Q g*(E.map (fun i=>(forestExpandedCutChart A C T J μ).factor none g i)).prod) f =
    forestChartIntegrate H B (fun g=>Q g*(B.map (fun i=>(C.cut J μ).factor none g i)).prod) f := by
  dsimp only
  have he : (fun g=>Q g*((B.flatMap (forestCutExpandedWord C J w)).map
        (fun i=>(forestExpandedCutChart A C T J μ).factor none g i)).prod) =
      (fun g=>Q g*(B.map (forestCutExpansionFactor A C J μ w g)).prod) := by
    funext g
    rw [forest_expand_all_word_factors A C H T J μ w hTrace B
      (fun i hi=>hBset ▸ List.mem_toFinset.mpr hi)]
  rw [he,forest_chart_integrate_perm H _ _ (forest_expansion_roster_perm_core C J w B),
    forest_chart_integrate_append]
  congr 1
  funext g
  exact forest_chart_cut_expand_all A C H T J w hTrace rank hC μ B hB hBset Q hQ g
end
end JSP960.CriticalQuery.FixedSample

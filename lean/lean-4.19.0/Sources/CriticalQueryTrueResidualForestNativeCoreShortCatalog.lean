module

public import CriticalQueryTrueResidualForestNativeCoreIntensityStability
public import CriticalQueryTrueResidualForestNativeRingShortBracket
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem forest_short_induced_tape_weight (G : SimpleGraph V) (hTF : NoTriangle G)
    {n : ℕ} [NeZero n]
    (hStep : ∀ i j : Fin n, forestTapeNonadjacent i j → j=(i+1)+1 ∨ i=(j+1)+1) :
    (∑ g : (Fin n→V),if forestInducedTape G g then forestCyclicTapeWeight (forestAdjMatrix G) g else 0) =
    forestInjectiveCycleWeight (n:=n) (forestAdjMatrix G) := by
  classical
  unfold forestInjectiveCycleWeight
  apply sum_congr rfl
  intro g _
  by_cases hA : ∀ i,G.Adj (g i) (g (i+1))
  · have hNo : ¬∃ i j,forestTapeNonadjacent i j∧G.Adj (g i) (g j) := by
      rintro ⟨i,j,hij,hC⟩
      rcases hStep i j hij with h|h
      · rw [h] at hC
        exact hTF _ _ _ (hA i) hC (hA (i+1))
      · rw [h] at hC
        exact hTF _ _ _ (hA j) (G.symm.symm _ _ hC) (hA (j+1))
    simp only [forestInducedTape,hNo,not_false_eq_true,and_true]
  · push Not at hA
    obtain ⟨i,hi⟩ := hA
    have hz : forestCyclicTapeWeight (forestAdjMatrix G) g=0 :=
      prod_eq_zero (mem_univ i) (by simp [forestAdjMatrix,hi])
    simp only [hz,ite_self]

theorem forest_short_chordless_core_raw (G : SimpleGraph V) (hTF : NoTriangle G) :
    ((8:ℝ)*(forestCoreCatalogLength G 4).card =
       forestInjectiveCycleWeight (n:=4) (forestAdjMatrix G)) ∧
    ((10:ℝ)*(forestCoreCatalogLength G 5).card =
       forestInjectiveCycleWeight (n:=5) (forestAdjMatrix G)) := by
  have h4 : ∀ i j : Fin 4,forestTapeNonadjacent i j → j=(i+1)+1 ∨ i=(j+1)+1 := by
    unfold forestTapeNonadjacent
    decide
  have h5 : ∀ i j : Fin 5,forestTapeNonadjacent i j → j=(i+1)+1 ∨ i=(j+1)+1 := by
    unfold forestTapeNonadjacent
    decide
  have h := forest_core_catalog_doob_weight G 1 (fun _=>1) (fun _=>one_ne_zero) 2 (by decide)
  have h' := forest_core_catalog_doob_weight G 1 (fun _=>1) (fun _=>one_ne_zero) 3 (by decide)
  have he : forestPerronTransition (forestAdjMatrix G) 1 (fun _=>1)=forestAdjMatrix G := by
    funext x y
    simp [forestPerronTransition]
  rw [he,forest_short_induced_tape_weight G hTF h4] at h
  rw [he,forest_short_induced_tape_weight G hTF h5] at h'
  norm_num at h h'
  exact ⟨h.symm,h'.symm⟩

theorem forest_short_chordless_core_p3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : NoTriangle G) (L U : ℝ)
    (hP : ∀ a d,a≠d→L≤residualSimpleThreePaths G a d ∧ residualSimpleThreePaths G a d≤U) :
    (L*(∑ a,degreeReal G a)≤8*(forestCoreCatalogLength G 4).card ∧
      8*(forestCoreCatalogLength G 4).card≤U*(∑ a,degreeReal G a)) ∧
    (L*(∑ a,degreeReal G a*(degreeReal G a-1))≤10*(forestCoreCatalogLength G 5).card ∧
      10*(forestCoreCatalogLength G 5).card≤U*(∑ a,degreeReal G a*(degreeReal G a-1))) := by
  obtain ⟨h4,h5⟩ := forest_short_chordless_core_raw G hTF
  rw [h4,h5,←forest_off_codegree_degree_factorial]
  exact forest_short_cycle_uniform_p3_bracket G hTF L U hP

#print axioms forest_short_chordless_core_p3
#print axioms forest_short_chordless_core_raw
end
end JSP960.CriticalQuery.FixedSample

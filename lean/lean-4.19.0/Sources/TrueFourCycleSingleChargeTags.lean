module

public import TrueFourCycleGeometricRawTail
@[expose] public section

/-! Physical clocks shared by two retained ancestry routes are paid
once: each distinct kept type is assigned to one witnessing chain.
Selection preserves the original strict order as a subsequence and
costs at most J^b labelled chain words, not another factorial. -/
namespace JSP960.TrueFourCycle
noncomputable section
open scoped List

variable {O T V : Type*} [LinearOrder V] [DecidableEq T]

def selectedOwnedMarks {J b : ℕ} (kind : O → T) (keys : Fin b ↪ T)
    (assign : Fin b → Fin J) (chains : Fin J → List O) (j : Fin J) : List O := by
  classical
  exact (chains j).filter (fun o => decide (∃ i, keys i = kind o ∧ assign i = j))

theorem selectedOwnedMarks_sublist {J b : ℕ} (kind : O → T) (keys : Fin b ↪ T)
    (assign : Fin b → Fin J) (chains : Fin J → List O) (j : Fin J) :
    selectedOwnedMarks kind keys assign chains j <+ chains j := by
  unfold selectedOwnedMarks
  exact List.filter_sublist

theorem selectedOwnedMarks_paid_type_disjoint {J b : ℕ} (kind : O → T) (keys : Fin b ↪ T)
    (assign : Fin b → Fin J) (chains : Fin J → List O) {j k : Fin J} (hjk : j ≠ k) :
    List.Disjoint ((selectedOwnedMarks kind keys assign chains j).map kind)
      ((selectedOwnedMarks kind keys assign chains k).map kind) := by
  classical
  intro T₀ hJ hK
  obtain ⟨o,hO,rfl⟩ := List.mem_map.mp hJ
  obtain ⟨p,hP,hEq⟩ := List.mem_map.mp hK
  obtain ⟨a,hA,ha⟩ := of_decide_eq_true (List.mem_filter.mp hO).2
  obtain ⟨b,hB,hb⟩ := of_decide_eq_true (List.mem_filter.mp hP).2
  have he : a = b := keys.injective (hA.trans (hEq.symm.trans hB.symm))
  exact hjk (ha.symm.trans (he ▸ hb))

theorem assign_paid_marks_to_actual_chains {J b : ℕ} (kind : O → T) (keys : Fin b ↪ T)
    (chains : Fin J → List O) (prio : Fin J → O → V)
    (hCover : ∀ i, ∃ j : Fin J, keys i ∈ (chains j).map kind)
    (hOrder : ∀ j, (chains j).Pairwise (fun a b => prio j b < prio j a))
    (hDistinct : ∀ j, ((chains j).map kind).Nodup) :
    ∃ assign : Fin b → Fin J,
      (∀ i, keys i ∈ (selectedOwnedMarks kind keys assign chains (assign i)).map kind) ∧
      (∀ j, (selectedOwnedMarks kind keys assign chains j).Pairwise
        (fun a b => prio j b < prio j a)) ∧
      (∀ j, ((selectedOwnedMarks kind keys assign chains j).map kind).Nodup) ∧
      Fintype.card (Fin b → Fin J) = J^b := by
  classical
  choose j hJ using hCover
  refine ⟨j,?_,?_,?_,by simp⟩
  · intro i
    obtain ⟨o,ho,he⟩ := List.mem_map.mp (hJ i)
    exact List.mem_map.mpr ⟨o,List.mem_filter.mpr ⟨ho,decide_eq_true ⟨i,he.symm,rfl⟩⟩,he⟩
  · intro i
    exact (hOrder i).sublist (selectedOwnedMarks_sublist kind keys j chains i)
  · intro i
    exact (hDistinct i).sublist ((selectedOwnedMarks_sublist kind keys j chains i).map kind)

end
end JSP960.TrueFourCycle


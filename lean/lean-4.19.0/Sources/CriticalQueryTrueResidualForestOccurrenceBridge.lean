module

public import CriticalQueryTrueResidualForestOccurrences
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

def forestBranchPsi (H : Finset X) (w : X→ℝ) (P : X→X→ℝ) (phi : ForestShape→X→ℝ)
    (t : ForestShape) (x : X) : ℝ :=
  phi t x*(forestScaled H w P phi t).2 x

def forestBranchMessage (H : Finset X) (w : X→ℝ) (P : X→X→ℝ) (phi : ForestShape→X→ℝ)
    (t : ForestShape) : X→ℝ :=
  forestMessage H w P (forestBranchPsi H w P phi t)

theorem forest_child_messages_exact (H : Finset X) (w : X→ℝ) (P : X→X→ℝ)
    (phi : ForestShape→X→ℝ) (t : ForestShape) (x : X) :
    (forestScaled H w P phi t).2 x =
      (t.childList.map (fun c=>1+forestBranchMessage H w P phi c x)).prod := by
  induction t with
  | nil => rfl
  | cons c s hc hs =>
    simp only [forestScaled,ForestShape.childList,List.map_cons,List.prod_cons]
    rw [←hs]
    unfold forestBranchMessage forestBranchPsi forestMessage
    ring

theorem forest_occurrence_recursion (H : Finset X) (w : X→ℝ) (P : X→X→ℝ)
    (phi : ForestShape→X→ℝ) (b : ℕ) (v : ForestOccurrence b) (x : X) :
    forestBranchMessage H w P phi v.1.val x = forestMessage H w P
      (fun y=>(1+(phi v.1.val y-1))*∏ j ∈ forestOccurrenceChildren b v,
        (1+forestBranchMessage H w P phi j.1.val y)) x := by
  unfold forestBranchMessage
  congr 2
  funext y
  rw [add_sub_cancel]
  change phi v.1.val y*(forestScaled H w P phi v.1.val).2 y =
    phi v.1.val y * ∏ j ∈ forestOccurrenceChildren b v,(1+forestBranchMessage H w P phi j.1.val y)
  rw [forestOccurrence_children_prod b v (fun c=>1+forestBranchMessage H w P phi c y),forest_child_messages_exact]

theorem forest_norm_factor_origin (H : Finset X) (w : X→ℝ) (P : X→X→ℝ)
    (phi : ForestShape→X→ℝ) (t : ForestShape) (z : ℝ)
    (hz : z∈forestNormFactors H w P phi t) :
    ∃ c : ForestShape,c.maxWidth≤t.maxWidth ∧ z=forestExpect H w (forestBranchPsi H w P phi c) := by
  induction t with
  | nil => simp [forestNormFactors] at hz
  | cons c s hc hs =>
    simp only [forestNormFactors,List.mem_cons,List.mem_append] at hz
    rcases hz with hz|(hz|hz)
    · exact ⟨c,(le_max_left c.maxWidth s.maxWidth).trans (le_max_right _ _),hz⟩
    · obtain ⟨a,ha,hea⟩ := hc hz
      exact ⟨a,ha.trans ((le_max_left c.maxWidth s.maxWidth).trans (le_max_right _ _)),hea⟩
    · obtain ⟨a,ha,hea⟩ := hs hz
      exact ⟨a,ha.trans ((le_max_right c.maxWidth s.maxWidth).trans (le_max_right _ _)),hea⟩

end
end JSP960.CriticalQuery.FixedSample

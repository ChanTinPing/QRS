module

public import CriticalQueryActualCohortTape
@[expose] public section

/-!
# A tracked cohort prefix is a literal interval of the true pop tape
The test interval can be picked after observing the queue because the
predictable score concentration has already covered all deterministic
interval endpoints. No hidden older labels are resampled.
-/
namespace JSP960.CriticalQuery.FIFO
variable {V : Type*}
noncomputable section

theorem trailing_pops_suffix (tape : List (Option (V×List V))) :
    ∃ b,tape=b++(trailingPops [] tape).map some := by
  induction tape using List.reverseRecOn with
  | nil => exact ⟨[],rfl⟩
  | append_singleton tape s ih =>
    rcases s with _ | b
    · refine ⟨tape++[none],?_⟩
      simp [trailingPops,List.foldl_append]
    · obtain ⟨start,h⟩ := ih
      exact ⟨start,by
        simp only [trailingPops,List.foldl_append,List.foldl_cons,List.foldl_nil,List.map_append,List.map_cons,List.map_nil]
        change tape++[some b]=start++((trailingPops [] tape).map some++[some b])
        rw [←List.append_assoc,←h]⟩

theorem component_group_segment {Q : Queue V} (C : CohortBook Q) (group : CohortBatches V)
    (h : group=C.scanned ∨ group∈C.history) :
    ∃ before after,componentBatches C=before++group++after := by
  rcases h with rfl|h
  · exact ⟨C.history.reverse.flatten,[],by simp [componentBatches]⟩
  · have hr : group∈C.history.reverse := List.mem_reverse.mpr h
    have splitMem (ys : List (CohortBatches V)) (hy : group∈ys) :
        ∃ before after,ys=before++group::after := by
      induction ys with
      | nil => simp at hy
      | cons y ys ih =>
        rcases List.mem_cons.mp hy with rfl|hY
        · exact ⟨[],ys,rfl⟩
        · obtain ⟨a,b,hS⟩ := ih hY
          exact ⟨y::a,b,by simp only [List.cons_append,hS]⟩
    obtain ⟨before,after,hE⟩ := splitMem _ hr
    refine ⟨before.flatten,after.flatten++C.scanned,?_⟩
    unfold componentBatches
    rw [hE]
    simp [List.flatten_append,List.append_assoc]

theorem component_prefix_is_tape_interval {Q : Queue V} (C : CohortBook Q)
    (tape : List (Option (V×List V))) (hC : componentBatches C=trailingPops [] tape)
    (group done rest : CohortBatches V) (hG : group=C.scanned ∨ group∈C.history)
    (hP : group=done++rest) :
    ∃ before after,tape=before++done.map some++after := by
  obtain ⟨start,hT⟩ := trailing_pops_suffix tape
  obtain ⟨before,after,hGrp⟩ := component_group_segment C group hG
  refine ⟨start++before.map some,rest.map some++after.map some,?_⟩
  rw [hT,←hC,hGrp,hP]
  simp [List.map_append,List.append_assoc]

#print axioms component_prefix_is_tape_interval
end
end JSP960.CriticalQuery.FIFO

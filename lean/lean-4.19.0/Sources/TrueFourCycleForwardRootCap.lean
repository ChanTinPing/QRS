module

public import TrueFourCycleTrueForwardForest
public import TrueFourCycleTrueSharedClockOrder
@[expose] public section

/-! Only the two appearances of the genuinely resampled priority
can be roots of the actual forward history. No later chronology
needs to be restarted or assigned an additional root. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
noncomputable section

def changedFlags {E : Type*} (T : SharedDeleteMark E) : Bool :=
  decide (T.onLeft≠T.onRight)

theorem actual_resample_schedule_only_two_possible_roots
    {d : ℕ} (label : Fin d → Offer) (i : Fin d) (x : RawTwoTape d) :
    ((trueResampleSchedule label i x).filter changedFlags).length=2 := by
  let select := fun q : Fin d × Bool => decide (q.1=i)
  have hEq : ((twoClockOrder i x).filter (changedFlags ∘ trueFlaggedMark label i)) =
      (twoClockOrder i x).filter select := by
    apply List.filter_congr
    intro q hq
    have hr : q∈twoClockRoster i := (List.mergeSort_perm _ _).mem_iff.mp hq
    exact Bool.decide_congr (twoClock_flags_disagree_exact i q hr)
  have hP : ((twoClockRoster i).filter select).Perm [(i,true),(i,false)] := by
    apply (List.perm_ext_iff_of_nodup ((twoClockRoster_nodup i).filter select) (by simp)).mpr
    intro q
    obtain ⟨j,b⟩ := q
    cases b <;> simp [select,Prod.ext_iff]
  unfold trueResampleSchedule
  rw [List.filter_map,hEq,List.length_map]
  have hOrd := ((List.mergeSort_perm (twoClockRoster i) (fun a b => decide (x a≤x b))).filter select).length_eq
  exact hOrd.trans hP.length_eq

theorem actual_resample_active_forest_at_most_two_root_marks
    {d : ℕ} (H : Finset Edge) (label : Fin d → Offer) (i : Fin d) (x : RawTwoTape d) :
    ((actualActiveDeleteTrace (H,H) (trueResampleSchedule label i x)).filter changedFlags).length≤2 := by
  have h := (actualActiveDeleteTrace_sublist (H,H) (trueResampleSchedule label i x)).filter changedFlags
  exact h.length_le.trans_eq (actual_resample_schedule_only_two_possible_roots label i x)

theorem actual_shared_ancestry_owned_once {E : Type*} [DecidableEq E]
    (H : Finset E) (L : List (SharedDeleteMark E))
    (i j k : Fin (actualActiveDeleteTrace (H,H) L).length)
    (hi : k∈actualActiveAncestry H L i) (hj : k∈actualActiveAncestry H L j) :
    List.IsPrefix (actualActiveAncestry H L k) (actualActiveAncestry H L i) ∧
      List.IsPrefix (actualActiveAncestry H L k) (actualActiveAncestry H L j) :=
  ⟨actualActiveAncestry_prefix_at_shared_mark H L i k hi,
    actualActiveAncestry_prefix_at_shared_mark H L j k hj⟩

end
end JSP960.TrueFourCycle


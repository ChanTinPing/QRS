module

public import CriticalQueryActualLateFiniteSpliceReadout
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO Reference
noncomputable section

theorem chronological_marked_readout_takes_prefix {C X A : Type*}
    [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    (marks : List (C×X)→C→X→Finset A) (n j : ℕ) (hj : j≤n)
    (h : List (C×X)) (w : Path (C×X) n) :
    let z := chronologicalMarkedReadout marks n h w
    (takeTape n j hj z.1,takeTape n j hj z.2)=chronologicalMarkedReadout marks j h (takeTape n j hj w) := by
  induction n generalizing j h with
  | zero =>
    have he : j=0:=by omega
    subst j
    rfl
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      obtain ⟨a,w⟩:=w
      rw [chronological_marked_readout_succ]
      change _=chronologicalMarkedReadout marks (j+1) h (a,takeTape n j _ w)
      rw [chronological_marked_readout_succ]
      exact congrArg (fun z : Path C j×Path (Finset A) j=>
        ((a.1,z.1),(marks h a.1 a.2,z.2))) (ih j (Nat.le_of_succ_le_succ hj) (a::h) w)

theorem chronological_marked_readout_count_projection {C X A : Type*}
    [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    (marks : List (C×X)→C→X→Finset A) (n : ℕ) (h : List (C×X)) (w : Path (C×X) n) :
    (chronologicalMarkedReadout marks n h w).1=mapPath Prod.fst n w := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,w⟩:=w
    rw [chronological_marked_readout_succ]
    exact Prod.ext rfl (ih (a::h) w)

theorem reference_exact_mark_tape_take_prefix {V : Type*} [DecidableEq V]
    (R : Finset V) (W n j : ℕ) (hj : j≤n) (d : V) (x : Finset V→Bool) :
    takeTape n j hj (refMacroExactMarkPath R W n d x)=refMacroExactMarkPath R W j d x := by
  rw [ref_macro_mark_path_is_report_path,ref_macro_mark_path_is_report_path,report_path_take_prefix]

theorem true_visible_stopped_prefix_literal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W r K n : ℕ) (d : V)
    (w : Path (IntegerAction W×OrderedArrival W V) n) (j : Fin (n+1))
    (hs : firstLateEmpty K n (mapPath Prod.fst n w)=some j.val) :
    let Gm := actualLateMaskMarkSet G W r 0 0 d
    exactLateStopReadout W K n r (chronologicalMarkedReadout Gm n [] w)=
      some ⟨j,chronologicalMarkedReadout Gm j.val [] (takeTape n j.val (Nat.le_of_lt_succ j.isLt) w)⟩ := by
  let Gm := actualLateMaskMarkSet G W r 0 0 d
  change exactLateStopReadout W K n r (chronologicalMarkedReadout Gm n [] w)=_
  unfold exactLateStopReadout
  simp only [chronological_marked_readout_count_projection,hs,dite_eq_left j.isLt]
  congr 1
  exact Sigma.ext rfl (heq_of_eq (chronological_marked_readout_takes_prefix Gm n j.val
    (Nat.le_of_lt_succ j.isLt) [] w))

theorem reference_visible_stopped_prefix_literal {V : Type*} [DecidableEq V]
    (R : Finset V) (W K n : ℕ) (d : V) (x : Finset V→Bool) (j : Fin (n+1))
    (hs : firstLateEmpty K n (refMacroCountPath R W n x)=some j.val) :
    exactLateStopReadout W K n R.card (refMacroCountPath R W n x,refMacroExactMarkPath R W n d x)=
      some ⟨j,(refMacroCountPath R W j.val x,refMacroExactMarkPath R W j.val d x)⟩ := by
  unfold exactLateStopReadout
  simp only [hs,dite_eq_left j.isLt]
  simp only [reference_exact_mark_tape_take_prefix,refMacroCountPath,report_path_take_prefix]

#print axioms true_visible_stopped_prefix_literal
#print axioms reference_visible_stopped_prefix_literal
end
end JSP960.CriticalQuery.FixedSample

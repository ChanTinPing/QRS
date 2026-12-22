module

public import CriticalQueryActualLateCalendarSupport
public import CriticalQueryActualLateMarkDebtRows
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section
variable {C X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
theorem take_tape_zips_count_labels (n j : ℕ) (hj : j≤n) (a : Path C n) (z : Path X n) :
    takeTape n j hj (zipCountLabels n a z)=zipCountLabels j (takeTape n j hj a) (takeTape n j hj z) := by
  induction n generalizing j with
  | zero =>
    have he : j=0 := by omega
    subst j
    rfl
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change ((a.1,z.1),takeTape n j _ (zipCountLabels n a.2 z.2))=
        ((a.1,z.1),zipCountLabels j (takeTape n j _ a.2) (takeTape n j _ z.2))
      rw [ih]

omit [DecidableEq X] in
theorem fixed_count_labels_prefix_mean (M : List (C×X)→C→FiniteLaw X)
    (n j : ℕ) (hj : j≤n) (h : List (C×X)) (a : Path C n) (f : Path X j→ℝ) :
    pathMean (fixedCountExplicitUpdates M n h a) (fun z=>f (takeTape n j hj z))=
      pathMean (fixedCountExplicitUpdates M j h (takeTape n j hj a)) f := by
  induction n generalizing j h with
  | zero =>
    have he : j=0 := by omega
    subst j
    have heq : (fun z : Path X 0=>f (takeTape 0 0 hj z))=f := by
      funext z
      cases z
      rfl
    unfold fixedCountExplicitUpdates
    rw [heq]
  | succ n ih =>
    cases j with
    | zero =>
      change PUnit → ℝ at f
      have heq (z : PUnit) : f z=f PUnit.unit := by cases z; rfl
      change pathMean (fixedCountExplicitUpdates M (n+1) h a) (fun _=>f PUnit.unit)=
        pathMean (nilLaw : FiniteLaw PUnit) f
      unfold pathMean
      simp_rw [heq]
      simp only [←sum_mul,FiniteLaw.total,one_mul]
    | succ j =>
      change X × Path X j → ℝ at f
      let Q := M h a.1
      let P := fun x=>fixedCountExplicitUpdates M n ((a.1,x)::h) a.2
      let P' := fun x=>fixedCountExplicitUpdates M j ((a.1,x)::h) (takeTape n j (by omega) a.2)
      change pathMean (join Q P) (fun w=>f (w.1,takeTape n j (by omega) w.2))=
        pathMean (join Q P') f
      rw [pathMean_join_exact,pathMean_join_exact]
      apply sum_congr rfl
      intro x _
      congr 1
      exact ih j (by omega) ((a.1,x)::h) a.2 (fun z=>f (x,z))

omit [DecidableEq X] in
theorem actual_frozen_physical_row_expectation_prefix
    (M : List (C×X)→C→FiniteLaw X) (f : List (C×X)→ℝ)
    (n j : ℕ) (hj : j≤n) (h : List (C×X)) (c : Path C n) :
    pathMean (fixedCountExplicitUpdates M n h c) (fun w=>f
      (finalHistory j h (takeTape n j hj (zipCountLabels n c w))))=
    pathMean (fixedCountExplicitUpdates M j h (takeTape n j hj c))
      (fun w=>f (finalHistory j h (zipCountLabels j (takeTape n j hj c) w))) := by
  simp_rw [take_tape_zips_count_labels]
  exact fixed_count_labels_prefix_mean M n j hj h c
    (fun w=>f (finalHistory j h (zipCountLabels j (takeTape n j hj c) w)))

#print axioms actual_frozen_physical_row_expectation_prefix
end
end JSP960.CriticalQuery.Predictable


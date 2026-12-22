module

public import CriticalQueryOrderedCountDisintegration
public import CriticalQueryActualLateCountWidthTail
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_late_eventmass_as_mean {Z : Type*} [Fintype Z]
    (P : FiniteLaw Z) (E : Z→Prop) [DecidablePred E] :
    eventMass P E=pathMean P (fun z=>(if E z then 1 else 0 : ℝ)) := by
  unfold pathMean eventMass
  rw [sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases hz : E z <;> simp [hz]

theorem actual_ordered_lift_count_event_exact
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (L : List (IntegerAction W)→FiniteLaw (IntegerAction W))
    (n : ℕ) (h : List (IntegerAction W×OrderedArrival W V))
    (E : Path (IntegerAction W) n→Prop) [DecidablePred E] :
    eventMass (pathLaw (orderedLiftKernel G T W L) h n)
      (fun w=>E (mapPath Prod.fst n w))=eventMass (pathLaw L (h.map Prod.fst) n) E := by
  classical
  have hZip (a : Path (IntegerAction W) n) (z : Path (OrderedArrival W V) n) :
      mapPath Prod.fst n (zipCountLabels n a z)=a :=
    congrArg Prod.fst ((countLabelEquiv n).symm_apply_apply (a,z))
  let F (w : Path (IntegerAction W×OrderedArrival W V) n) : ℝ :=
    if E (mapPath Prod.fst n w) then 1 else 0
  let R (a : Path (IntegerAction W) n) : ℝ := if E a then 1 else 0
  rw [actual_late_eventmass_as_mean,actual_late_eventmass_as_mean]
  change pathMean (pathLaw (orderedLiftKernel G T W L) h n) F=pathMean (pathLaw L (h.map Prod.fst) n) R
  rw [ordered_reference_fixed_counts_disintegrate]
  apply sum_congr rfl
  intro a _
  congr 1
  have hC : ∀ z, F (zipCountLabels n a z)=R a := fun z=>by simp only [F,R,hZip]
  simp only [pathMean,hC,←sum_mul,FiniteLaw.total,one_mul]

theorem actual_late_takeTape_project {X Y : Type*} (f : X→Y)
    (n m : ℕ) (hm : m≤n) (w : Path X n) :
    mapPath f m (takeTape n m hm w)=takeTape n m hm (mapPath f n w) := by
  induction n generalizing m with
  | zero =>
    have he : m=0 := by omega
    subst m
    rfl
  | succ n ih =>
    cases m with
    | zero => rfl
    | succ m =>
      simp only [mapPath,takeTape,ih]
      rfl

theorem actual_late_history_project {X Y : Type*} (f : X→Y)
    (n : ℕ) (h : List X) (w : Path X n) :
    (finalHistory n h w).map f=finalHistory n (h.map f) (mapPath f n w) := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    exact ih (w.1::h) w.2

#print axioms actual_ordered_lift_count_event_exact
end
end JSP960.CriticalQuery.FixedSample

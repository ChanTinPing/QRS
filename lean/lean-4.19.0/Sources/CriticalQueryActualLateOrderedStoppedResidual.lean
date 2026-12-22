module

public import CriticalQueryActualLateStoppingTape
public import CriticalQueryActualLateOrderedHoleSplice
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ordered_take_sample_tape_law (G : SimpleGraph V) [DecidableRel G.Adj] (W : ℕ) (S : Finset V)
    (T : CanonicalCursor V) (n j : ℕ) (hj : j≤n) :
    letI : DecidableEq (Path (IntegerAction W×OrderedArrival W V) j) := Classical.decEq _
    mapLaw (orderedSampleTape G W S n T) (takeTape n j hj)=orderedSampleTape G W S j T := by
  classical
  let : DecidableEq (Path (IntegerAction W×OrderedArrival W V) j) := Classical.decEq _
  apply finite_law_eq_of_path_means
  intro f
  rw [pathMean_mapLaw]
  change pathMean (orderedSampleTape G W S n T) (fun z=>f (takeTape n j hj z))=
    pathMean (orderedSampleTape G W S j T) f
  induction n generalizing j T with
  | zero =>
    have h : j=0:=by omega
    subst j
    congr 1
  | succ n ih =>
    cases j with
    | zero =>
      change pathMean (orderedSampleTape G W S (n+1) T) (fun _=>f PUnit.unit)=
        pathMean (nilLaw : FiniteLaw (Path (IntegerAction W×OrderedArrival W V) 0)) f
      rw [finite_path_mean_const]
      simp [pathMean,nilLaw]
      erw [Finset.sum_singleton]
    | succ j =>
      let P := trueOrderedSampleRow G W T S
      let C := fun a : IntegerAction W×OrderedArrival W V=>orderedCanonicalAdvance G W T a.2
      change pathMean (join P (fun a=>orderedSampleTape G W S n (C a))) (fun w=>f (w.1,takeTape n j _ w.2))=
        pathMean (join P (fun a=>orderedSampleTape G W S j (C a))) f
      erw [pathMean_join_exact,pathMean_join_exact]
      unfold pathMean
      apply sum_congr rfl
      intro a _
      congr 1
      exact ih (C a) j (Nat.le_of_succ_le_succ hj) (fun v=>f (a,v))

theorem takeTape_mapPath_commute {A B : Type*} (f : A→B) (n j : ℕ) (hj : j≤n) (w : Path A n) :
    takeTape n j hj (mapPath f n w)=mapPath f j (takeTape n j hj w) := by
  induction n generalizing j with
  | zero =>
    have h : j=0:=by omega
    subst j
    rfl
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change (f w.1,takeTape n j _ (mapPath f n w.2))=(f w.1,mapPath f j (takeTape n j _ w.2))
      rw [ih]

omit [Fintype V] [DecidableEq V] in
theorem ordinal_first_late_empty_on_fine_prefix {W : ℕ} (K n j : ℕ) (hj : j≤n)
    (w : Path (IntegerAction W×OrderedArrival W V) n) :
    firstLateEmpty K n (mapPath Prod.fst n w)=some j↔
      firstLateEmpty K j (mapPath Prod.fst j (takeTape n j hj w))=some j := by
  rw [first_late_empty_prefix_property K n j hj,takeTape_mapPath_commute]

set_option maxHeartbeats 950000 in
/-- This expectation identity keeps the original retained set and uses the
first genuine count-prefix stopping time. Conditioning on an exact stopped
fine tape does not alter the residual uniform slice beyond changing its
observed population and quota. -/
theorem ordered_sample_first_late_empty_residual
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W K n j : ℕ)
    (hj : j≤n) (hCap : ∀ x,(hostHits G x T.state.unseen).card≤W+2)
    (f : Path (IntegerAction W×OrderedArrival W V) j→Finset V→ℝ) :
    pathMean (orderedSampleJoint G T W n) (fun z=>
      let a := takeTape n j hj z.2
      let F := orderedForwardCursor G W j T a
      if firstLateEmpty K n (mapPath Prod.fst n z.2)=some j then f a (z.1∩F.state.unseen) else 0)=
    pathMean (orderedTrueTape G W j T) (fun a=>
      let F := orderedForwardCursor G W j T a
      if firstLateEmpty K j (mapPath Prod.fst j a)=some j then
        pathMean (retainedSliceLaw F.state.unseen F.quota F.valid) (f a) else 0) := by
  classical
  let A := Path (IntegerAction W×OrderedArrival W V) j
  let : DecidableEq A := Classical.decEq _
  let : DecidableEq (A×Finset V) := Classical.decEq _
  let F := orderedForwardCursor G W j T
  let h := fun a : A=>firstLateEmpty K j (mapPath Prod.fst j a)=some j
  let phi := fun aS : A×Finset V=>if h aS.1 then f aS.1 aS.2 else 0
  let g := fun z : Finset V×A=>(z.2,z.1∩(F z.2).state.unseen)
  have hea :
      (fun z : Finset V×Path (IntegerAction W×OrderedArrival W V) n=>
        if firstLateEmpty K n (mapPath Prod.fst n z.2)=some j then
          f (takeTape n j hj z.2) (z.1∩(F (takeTape n j hj z.2)).state.unseen) else 0)=
      (fun z=>phi (g (z.1,takeTape n j hj z.2))) := by
    funext z
    simp only [h,g,phi,ordinal_first_late_empty_on_fine_prefix K n j hj z.2]
  dsimp only
  rw [hea]
  have hShort :
      pathMean (orderedSampleJoint G T W n) (fun z=>phi (g (z.1,takeTape n j hj z.2)))=
        pathMean (orderedSampleJoint G T W j) (phi ∘ g) := by
    unfold orderedSampleJoint
    rw [pathMean_join_exact,pathMean_join_exact]
    unfold pathMean
    apply sum_congr rfl
    intro S _
    congr 1
    have ht := ordered_take_sample_tape_law G W S T n j hj
    have q1 := congrArg (fun q : FiniteLaw A=>pathMean q (fun a=>phi (g (S,a)))) ht
    change pathMean (mapLaw (orderedSampleTape G W S n T) (takeTape n j hj)) (fun a=>phi (g (S,a)))=
      pathMean (orderedSampleTape G W S j T) (fun a=>phi (g (S,a))) at q1
    rw [pathMean_mapLaw] at q1
    exact q1
  rw [hShort,←pathMean_mapLaw]
  have hJ := ordered_sample_joint_true_tape_and_residual G T W j hCap
  change mapLaw (orderedSampleJoint G T W j) g=_ at hJ
  rw [hJ,pathMean_join_exact]
  unfold pathMean
  apply sum_congr rfl
  intro a _
  congr 1
  by_cases ha : h a
  · have hh : firstLateEmpty K j (mapPath Prod.fst j a)=some j:=ha
    simp [phi,h,hh]
  · have hh : ¬ firstLateEmpty K j (mapPath Prod.fst j a)=some j:=ha
    simp [phi,h,hh]

#print axioms ordered_sample_first_late_empty_residual
end
end JSP960.CriticalQuery.FixedSample

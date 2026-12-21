module

public import BookJointSurvivalSeedRun
@[expose] public section

/-! Measurable full replay transcripts, including invoke actions.
This allows projecting off unused dummy clocks in the genuine zero
branch with no nonmeasurable-set convention. -/

namespace JSP960.BookJointSurvival.Timeline
open FirstRead InvocationProgram MeasureTheory Set

instance countableAction {C O : Type*} [Countable C] [Countable O] : Countable (Action C O) :=
  Function.Injective.countable (f := fun a : Action C O =>
    match a with | .read c o => Sum.inl (c,o) | .invoke c o => Sum.inr (c,o))
    (by intro a b h; cases a <;> cases b <;> simp_all)
open scoped BigOperators

section Measurable
variable {X O C : Type*} [MeasurableSpace X] [Fintype O] [Countable C]
variable (get : X → O → ℝ) (hGet : ∀ o, Measurable fun x => get x o)
include hGet

theorem activation_order_measurable (os : List O) :
    MeasurableFibers (fun x => os.mergeSort (fun i j => decide (get x i ≤ get x j))) := by
  let q : X → (O × O → Bool) := fun x ij => decide (get x ij.1 ≤ get x ij.2)
  have hQ : MeasurableFibers q := by
    intro v
    simp only [q,funext_iff,Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro ij
    cases hv : v ij
    · simpa [hv] using measurableSet_lt (hGet ij.2) (hGet ij.1)
    · simpa [hv] using measurableSet_le (hGet ij.1) (hGet ij.2)
  exact hQ.comp (fun w => os.mergeSort (fun a b => w (a,b)))

private theorem timedBatch_fibers (runChild : O → X → List (Action C O) × Bool)
    (t : X → ℝ) (ht : Measurable t) (c : C)
    (hrun : ∀ o, MeasurableFibers (runChild o)) (ls : List O) :
    MeasurableFibers (fun x => timedBatch (fun o _ => runChild o x) c (t x)
      (ls.map fun o => (o,get x o))) := by
  classical
  induction ls with
  | nil => exact MeasurableFibers.const ([],true)
  | cons o ls ih =>
    let q : X → List (Action C O) × Bool := fun x =>
      timedBatch (fun p _ => runChild p x) c (t x) (ls.map fun p => (p,get x p))
    let combine (a : List (Action C O) × Bool) (x : X) :=
      if a.2 then (Action.invoke c o :: a.1,false)
      else (Action.invoke c o :: (a.1 ++ (q x).1),(q x).2)
    have hComb (a) : MeasurableFibers (combine a) := by
      cases ha : a.2
      · simpa [combine,ha,Function.comp_def] using ih.comp (fun b => (Action.invoke c o :: (a.1++b.1),b.2))
      · simpa [combine,ha] using MeasurableFibers.const (X := X) (Action.invoke c o :: a.1,false)
    have h := ((hrun o).select combine hComb).ite ih (measurableSet_lt (hGet o) ht)
    exact h

theorem timed_fibers (catalog : C → List O) (next : O → C) (fuel : ℕ)
    (c : C) (t : X → ℝ) (ht : Measurable t) :
    MeasurableFibers (fun x => timed (get x) catalog next fuel c (t x)) := by
  induction fuel generalizing c t with
  | zero => exact MeasurableFibers.const ([],true)
  | succ k ih =>
    let sub (o : O) (x : X) := timed (get x) catalog next k (next o) (get x o)
    have hs := (activation_order_measurable get hGet (catalog c)).select
      (fun ord x => timedBatch (fun o _ => sub o x) c (t x) (ord.map fun o => (o,get x o)))
      (fun ord => timedBatch_fibers get hGet sub t ht c (fun o => ih (next o) _ (hGet o)) ord)
    have h := hs.comp (fun a => ((catalog c).map (Action.read c) ++ a.1,a.2))
    convert h using 1
    funext x
    let ls := ((catalog c).mergeSort (fun i j => decide (get x i ≤ get x j))).map
      (fun o => (o,get x o))
    have hSortEq : ls = ordered (get x) (catalog c) := by
      exact List.map_mergeSort (l := catalog c) (f := fun o => (o,get x o))
        (r := fun i j => decide (get x i ≤ get x j))
        (s := fun a b => decide (a.2 ≤ b.2)) (by intros; rfl)
    have hB : timedBatch (fun o v => timed (get x) catalog next k (next o) v) c (t x) ls =
        timedBatch (fun o _ => sub o x) c (t x) ls := by
      apply timedBatch_congr_eligible
      intro p hp _
      obtain ⟨o,_,rfl⟩ := List.mem_map.mp hp
      rfl
    simp only [timed,Function.comp_apply,← hSortEq,hB]
    rfl

theorem timedBook_fibers (catalog : C → List O) (next : O → C) (fuel : ℕ)
    (cs : List C) (t : ℝ) :
    MeasurableFibers (fun x => timedBook (get x) catalog next fuel t cs) := by
  induction cs with
  | nil => exact MeasurableFibers.const ([],true)
  | cons c cs ih =>
    let q := fun x => timedBook (get x) catalog next fuel t cs
    let combine (a : List (Action C O) × Bool) (x : X) :=
      if a.2 then (a.1 ++ (q x).1,(q x).2) else (a.1,false)
    have hComb (a) : MeasurableFibers (combine a) := by
      cases ha : a.2
      · simpa [combine,ha] using MeasurableFibers.const (X := X) (a.1,false)
      · simpa [combine,ha,Function.comp_def] using ih.comp (fun b => (a.1++b.1,b.2))
    exact (timed_fibers get hGet catalog next fuel c (fun _ => t) measurable_const).select combine hComb

end Measurable
end JSP960.BookJointSurvival.Timeline


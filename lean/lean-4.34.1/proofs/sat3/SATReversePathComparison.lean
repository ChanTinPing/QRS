module

public import SATReverseQueueNativeKLBudget
@[expose] public section

/-! A full history comparison kernel for arbitrary masked physical
word continuations. The price is taken along the actual route, not
averaged over a fresh or postselected reverse branching process. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set Filter MeasureTheory ProbabilityTheory InformationTheory Finset
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport
variable {J : Type} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]

structure WordComparison (J : Type) [MeasurableSpace J] where
  law : ∀ a b : J, WordPath J a b → Bool → Measure (AtWordPort J)
  prob : ∀ a b p s,IsProbabilityMeasure (law a b p s)

def comparedPathLaw (W : ActualWordSides J) (C : WordComparison J) {a : J} (p : NativePathJob a) :
    Measure (AtWordPort J) :=
  match p.path with
  | none => markContinuation (W.law p.raw.side) p.raw.label
  | some r => C.law a p.raw.label r p.raw.side

theorem comparedPathLaw_probability (W : ActualWordSides J) (C : WordComparison J) {a : J}
    (p : NativePathJob a) : IsProbabilityMeasure (comparedPathLaw W C p) := by
  unfold comparedPathLaw
  cases p.path with
  | none =>
    let _ : IsFiniteMeasure (wordSocketLaw (W.law p.raw.side)) :=
      (W.same p.raw.side).symm ▸ W.finitePorts
    exact markContinuation_probability _ _
  | some r => exact C.prob a _ r _

def comparedQueueLaw (W : ActualWordSides J) (C : WordComparison J) {a : J}
    (q : List (NativePathJob a)) : Measure (NativeQueueLetter J) :=
  match q with
  | [] => Measure.dirac none
  | p::_ => if p.raw.remaining=0 then Measure.dirac none
      else (comparedPathLaw W C p).map some

theorem comparedQueueLaw_probability (W : ActualWordSides J) (C : WordComparison J) {a : J}
    (q : List (NativePathJob a)) : IsProbabilityMeasure (comparedQueueLaw W C q) := by
  cases q with
  | nil => change IsProbabilityMeasure (Measure.dirac (none : NativeQueueLetter J)); infer_instance
  | cons p tail =>
    rw [comparedQueueLaw]
    split
    · infer_instance
    · exact (Measure.isProbabilityMeasure_map_iff (μ:=comparedPathLaw W C p)
        (measurable_of_countable (some : AtWordPort J→NativeQueueLetter J)).aemeasurable).2
          (comparedPathLaw_probability W C p)

def comparedQueueKernel (W : ActualWordSides J) (C : WordComparison J) (D R : ℕ) (s : Bool)
    (a : J) (j : ℕ) : Kernel (LiveHistory (NativeQueueLetter J) j) (NativeQueueLetter J) :=
  ⟨fun h=>comparedQueueLaw W C (replayNativePathQueue D ⟨[],R,s,a⟩ j h),
    measurable_of_countable _⟩

instance comparedQueueKernel_markov (W : ActualWordSides J) (C : WordComparison J) (D R : ℕ)
    (s : Bool) (a : J) (j : ℕ) : IsMarkovKernel (comparedQueueKernel W C D R s a j) :=
  ⟨fun _=>comparedQueueLaw_probability W C _⟩

theorem comparedQueueLaw_charge (W : ActualWordSides J) (C : WordComparison J) (a : J)
    (F : ∀ b,WordPath J a b→ℝ≥0∞) (q : List (NativePathJob a))
    (h : ∀ b p s,klDiv (markContinuation (W.law s) b) (C.law a b p s) ≤ F b p) :
    klDiv (nativeQueueNextLaw W (q.map NativePathJob.raw)) (comparedQueueLaw W C q) ≤
      nativeHeadCost F q := by
  cases q with
  | nil => simp [nativeQueueNextLaw,comparedQueueLaw]
  | cons p tail =>
    rw [List.map_cons,nativeQueueNextLaw,comparedQueueLaw]
    by_cases hr : p.raw.remaining=0
    · simp [hr]
    rw [ite_eq_right hr,ite_eq_right hr]
    let _ : IsFiniteMeasure (wordSocketLaw (W.law p.raw.side)) :=
      (W.same p.raw.side).symm ▸ W.finitePorts
    let _ : IsProbabilityMeasure (markContinuation (W.law p.raw.side) p.raw.label) :=
      markContinuation_probability _ _
    let _ : IsProbabilityMeasure (comparedPathLaw W C p) := comparedPathLaw_probability W C p
    refine (klDiv_map_le _ _ (measurable_of_countable (some : AtWordPort J→NativeQueueLetter J))).trans ?_
    change klDiv _ (comparedPathLaw W C p) ≤ nativePathCost F p
    unfold comparedPathLaw nativePathCost
    cases p.path with
    | none => simp
    | some r => exact h _ r _

theorem comparedQueueKernel_charge (W : ActualWordSides J) (C : WordComparison J) (D R n : ℕ)
    (s : Bool) (F : ∀ a b,WordPath J a b→ℝ≥0∞)
    (h : ∀ a b p t,klDiv (markContinuation (W.law t) b) (C.law a b p t) ≤ F a b p) :
    (∑' a : J,W.portMass a*
      klDiv (markedTrace (nativeQueueKernel W D ⟨[],R,s,a⟩) n)
        (markedTrace (comparedQueueKernel W C D R s a) n)) ≤
    ∑ k∈range (R+1),∑' b : J,W.portMass b*
      actualRouteRead W (nativeAlternating k s).reverse b (fun a q=>F a b q.reverse) := by
  refine native_queue_aggregate_KL_reverse W D R n s (comparedQueueKernel W C D R s) F ?_
  intro a j _
  apply ae_of_all
  intro x
  change klDiv (nativeQueueNextLaw W (replayNativeQueue D ⟨[],R,s,a⟩ j x))
    (comparedQueueLaw W C (replayNativePathQueue D ⟨[],R,s,a⟩ j x)) ≤ _
  rw [← replayNativePathQueue_raw]
  exact comparedQueueLaw_charge W C a _ _ (h a)

#print axioms comparedQueueKernel_charge
end Response.SATModel.ReverseReport

module

public import TrueFourCycleSignedMeasurableTransfer
@[expose] public section

/-! The genuine marked brace as a six-bit finite eager protocol.
Both measured runs and the fixed-core comparison follow from
existing finite-eager measurability, with no new measurable-tape
assumption. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival.FirstRead
open MeasureTheory
noncomputable section

variable {O : Type*}

abbrev BraceBits := Bool × Bool × Bool × Bool × Bool × Bool

def bitReal (b : Bool) : ℝ := if b then 1 else 0

def braceBitsScore : BraceBits → ℝ
  | (a,a',b,b',c,c') => (bitReal a-bitReal a') *
      ((bitReal b-bitReal b')*bitReal c + bitReal b'*(bitReal c-bitReal c'))

def logicalBoolPlane (slot : O → Bool) (P : Program O ℝ Bool) : Program (O × Bool) ℝ Bool :=
  relabelProgram (fun o => (o,slot o)) P

def compiledActivePassiveBits {n : ℕ} (kind : O → Fin n) (pivot : Fin n)
    (F G H : Program O ℝ Bool) : Program (O × Bool) ℝ BraceBits :=
  bind (logicalBoolPlane (fun _ => false) F) fun f =>
  bind (logicalBoolPlane (pivotSlot kind pivot) F) fun f' =>
  bind (logicalBoolPlane (hybridSlot kind (pivot.val+1)) G) fun g =>
  bind (logicalBoolPlane (hybridSlot kind pivot.val) G) fun g' =>
  bind (logicalBoolPlane (hybridSlot kind (pivot.val+1)) H) fun h =>
  bind (logicalBoolPlane (hybridSlot kind pivot.val) H) fun h' =>
    .stop (f,f',g,g',h,h')

private theorem boolPlane_outcome {n : ℕ} (kind : O → Fin n)
    (slot : O → Bool) (P : Program O ℝ Bool) (x : RawTwoTape n) :
    ((logicalBoolPlane slot P).run (x ∘ rawKey kind)).2 =
      (P.run (fun o => x (kind o,slot o))).2 := by
  simp [logicalBoolPlane,run_relabelProgram,rawKey,Function.comp_def]

private theorem pivotSelector_correct {n : ℕ} (kind : O → Fin n) (i : Fin n)
    (x : RawTwoTape n) (o : O) :
    x (kind o,pivotSlot kind i o) = hybrid (pointSwap i x) n (kind o) := by
  unfold hybrid
  rw [ite_eq_left (kind o).isLt,pointSwap_apply]
  unfold pivotSlot
  by_cases h : kind o = i
  · simp only [h,ite_true,pointSwapIndex,Equiv.swap_apply_left]
  · rw [ite_eq_right h,pointSwapIndex,Equiv.swap_apply_of_ne_of_ne]
    · intro he; exact h (congrArg Prod.fst he)
    · intro he; exact h (congrArg Prod.fst he)

theorem compiledActivePassiveBits_score {n : ℕ} (kind : O → Fin n) (i : Fin n)
    (F G H : Program O ℝ Bool) (x : RawTwoTape n) :
    braceBitsScore ((compiledActivePassiveBits kind i F G H).run (x ∘ rawKey kind)).2 =
      activePassiveBrace i (fun y => bitReal (F.run (y ∘ kind)).2)
        (fun y => bitReal (G.run (y ∘ kind)).2) (fun y => bitReal (H.run (y ∘ kind)).2) x := by
  have he (o : O) : x (kind o,false) = hybrid x n (kind o) := by
    simp [hybrid,(kind o).isLt]
  unfold compiledActivePassiveBits
  simp only [run_bind,boolPlane_outcome,Program.run]
  simp_rw [he,pivotSelector_correct kind i]
  rfl

private theorem run_bind_measurableFibers {X A B : Type*} [MeasurableSpace X]
    [Countable O] [Countable A] [Countable B]
    (get : X → O → ℝ) (P : Program O ℝ A) (K : A → Program O ℝ B)
    (hP : MeasurableFibers (fun x => P.run (get x)))
    (hK : ∀ a, MeasurableFibers (fun x => (K a).run (get x))) :
    MeasurableFibers (fun x => (bind P K).run (get x)) := by
  simp only [run_bind]
  refine hP.select (g := fun w x => (w.1 ++ ((K w.2).run (get x)).1,
    ((K w.2).run (get x)).2)) ?_
  intro w
  exact (hK w.2).comp (fun z => (w.1 ++ z.1,z.2))

private theorem boolPlane_measurableFibers {X : Type*} [MeasurableSpace X] [Fintype O]
    (get : X → O × Bool → ℝ) (hGet : ∀ o, Measurable (fun x => get x o))
    (slot : O → Bool) (children : O → List O) (fuel : ℕ) (t : ℝ) (roots : List O) :
    MeasurableFibers (fun x => (logicalBoolPlane slot (scanner children fuel t roots)).run (get x)) := by
  let input (x : X) (o : O) := get x (o,slot o)
  have H := scanner_measurable input (fun o => hGet (o,slot o)) children fuel
    (fun _ => t) measurable_const roots
  simp only [logicalBoolPlane,run_relabelProgram]
  exact H.comp (fun z => (z.1.map (fun o => (o,slot o)),z.2))

theorem compiledEagerBraceBits_measurableFibers {X : Type*} [MeasurableSpace X] [Fintype O]
    (get : X → O × Bool → ℝ) (hGet : ∀ o, Measurable (fun x => get x o))
    {n : ℕ} (kind : O → Fin n) (i : Fin n) (children : O → List O) (fuel : ℕ)
    (tA tB tC : ℝ) (rA rB rC : List O) :
    MeasurableFibers (fun x =>
        (compiledActivePassiveBits kind i (scanner children fuel tA rA)
          (scanner children fuel tB rB) (scanner children fuel tC rC)).run (get x)) := by
  unfold compiledActivePassiveBits
  apply run_bind_measurableFibers get _ _ (boolPlane_measurableFibers get hGet _ _ _ _ _)
  intro a
  apply run_bind_measurableFibers get _ _ (boolPlane_measurableFibers get hGet _ _ _ _ _)
  intro a'
  apply run_bind_measurableFibers get _ _ (boolPlane_measurableFibers get hGet _ _ _ _ _)
  intro b
  apply run_bind_measurableFibers get _ _ (boolPlane_measurableFibers get hGet _ _ _ _ _)
  intro b'
  apply run_bind_measurableFibers get _ _ (boolPlane_measurableFibers get hGet _ _ _ _ _)
  intro c
  apply run_bind_measurableFibers get _ _ (boolPlane_measurableFibers get hGet _ _ _ _ _)
  intro c'
  exact MeasurableFibers.const ([],a,a',b,b',c,c')

/-- For the actual finite eager programme, fixed core clocks may be
pinned and measured signed clean-sector scores transfer exactly.
Only the geometric checking of the clean sector remains external. -/
theorem frozen_compiledEagerBraceBits_signed_exact [Fintype O] [DecidableEq O]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (kind : O → Fin n) (i : Fin n)
    (pins : (Fin n × Bool) → Option ℝ) (children : O → List O) (fuel : ℕ)
    (tA tB tC : ℝ) (rA rB rC : List O) :
    let P := freeze (pins ∘ rawKey kind) (compiledActivePassiveBits kind i
      (scanner children fuel tA rA) (scanner children fuel tB rB) (scanner children fuel tC rC))
    let score (r : List (O × Bool) × BraceBits) := braceBitsScore r.2
    (∫ x, physicalSigned (rawKey kind) P score x ∂(PriorityClockLaw.clockMeasure μ)) =
      ∫ x, logicalSigned (rawKey kind) P score x ∂(PriorityClockLaw.clockMeasure μ) := by
  dsimp only
  let p := compiledActivePassiveBits kind i
      (scanner children fuel tA rA) (scanner children fuel tB rB) (scanner children fuel tC rC)
  let I₀ := (O × Bool) ⊕ (Fin n × Bool)
  let pin₀ := pins ∘ rawKey kind
  have hm (g : (I₀ → ℝ) → O × Bool → ℝ) (hg : ∀ q, Measurable (fun x => g x q)) :
      MeasurableFibers (fun x => (freeze pin₀ p).run (g x)) := by
    let g' (x : I₀ → ℝ) (q : O × Bool) := (pin₀ q).getD (g x q)
    have hg' (q : O × Bool) : Measurable (fun x => g' x q) := by
      cases hp : pin₀ q
      · simpa [g',hp] using hg q
      · simp [g',hp,measurable_const]
    have h := compiledEagerBraceBits_measurableFibers g' hg' kind i children fuel
      tA tB tC rA rB rC
    simpa only [run_freeze,Function.comp_def,pin₀,p,g'] using
      h.comp (fun z => (z.1.filter (fun o => (pin₀ o).isNone),z.2))
  apply continuous_signed_exact_of_measurable_fibers μ
  · exact (hm (fun x o => x (.inr (rawKey kind o))) (fun o => measurable_pi_apply _)).comp Prod.fst
  · exact hm (fun x o => x (.inl o)) (fun o => measurable_pi_apply _)

end
end JSP960.TrueFourCycle

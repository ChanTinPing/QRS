module

public import BookJointSurvivalContinuous
public import BookSingleSurvivalEager
@[expose] public section

/-!
Measurable real-clock execution of the fixed finite eager scanner.
-/

namespace JSP960.BookJointSurvival.FirstRead
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
open MeasureTheory Set

/-- Measurable point fibers, sufficient for all events in a countable
transcript alphabet. -/
def MeasurableFibers {X Y : Type*} [MeasurableSpace X] (f : X → Y) : Prop :=
  ∀ y, MeasurableSet {x | f x = y}

theorem MeasurableFibers.event {X Y : Type*} [MeasurableSpace X] [Countable Y]
    {f : X → Y} (hf : MeasurableFibers f) (P : Y → Prop) :
    MeasurableSet {x | P (f x)} := by
  have h : {x | P (f x)} = ⋃ y : {y // P y}, {x | f x = y.val} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Subtype.exists]
    exact ⟨fun h => ⟨f x,h,rfl⟩,fun ⟨y,hy,he⟩ => he.symm ▸ hy⟩
  rw [h]
  exact MeasurableSet.iUnion fun y => hf y.val

theorem MeasurableFibers.comp {X Y Z : Type*} [MeasurableSpace X] [Countable Y]
    {f : X → Y} (hf : MeasurableFibers f) (g : Y → Z) :
    MeasurableFibers (g ∘ f) :=
  fun z => hf.event (fun y => g y = z)

theorem MeasurableFibers.select {X Y Z : Type*} [MeasurableSpace X] [Countable Y]
    {f : X → Y} (hf : MeasurableFibers f) (g : Y → X → Z)
    (hg : ∀ y, MeasurableFibers (g y)) :
    MeasurableFibers (fun x => g (f x) x) := by
  intro z
  have h : {x | g (f x) x = z} = ⋃ y, {x | f x = y} ∩ {x | g y x = z} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff]
    exact ⟨fun h => ⟨f x,rfl,h⟩,fun ⟨y,he,hy⟩ => he.symm ▸ hy⟩
  rw [h]
  exact MeasurableSet.iUnion fun y => (hf y).inter (hg y z)

theorem MeasurableFibers.ite {X Y : Type*} [MeasurableSpace X]
    {f g : X → Y} {test : X → Prop} [DecidablePred test]
    (hf : MeasurableFibers f) (hg : MeasurableFibers g) (ht : MeasurableSet {x | test x}) :
    MeasurableFibers (fun x => if test x then f x else g x) := by
  intro y
  have he : {x | (if test x then f x else g x) = y} =
      ({x | test x} ∩ {x | f x = y}) ∪ ({x | test x}ᶜ ∩ {x | g x = y}) := by
    ext x
    by_cases hx : test x <;> simp [hx]
  rw [he]
  exact (ht.inter (hf y)).union (ht.compl.inter (hg y))

theorem MeasurableFibers.const {X Y : Type*} [MeasurableSpace X] (y : Y) :
    MeasurableFibers (fun _ : X => y) := by
  intro z
  by_cases he : y = z <;> simp [he]

section Scanner
variable {X O : Type*} [MeasurableSpace X] [Fintype O]
variable (get : X → O → ℝ)
variable (hGet : ∀ o, Measurable fun x => get x o)
include hGet

private theorem sorted_from_values_measurable (os : List O) :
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

private theorem try_measurable_fixed_order
    (call : O → ℝ → Program O ℝ Bool) (t : X → ℝ) (ht : Measurable t)
    (hCall : ∀ o, MeasurableFibers
      (fun x => (call o (get x o)).run (get x))) (ord : List O) :
    MeasurableFibers (fun x => (tryChronological call (t x)
      (ord.map (fun o => (o,get x o)))).run (get x)) := by
  classical
  induction ord with
  | nil => exact MeasurableFibers.const ([],true)
  | cons o tail ih =>
    let p := fun x => (call o (get x o)).run (get x)
    let q := fun x => (tryChronological call (t x)
      (tail.map (fun j => (j,get x j)))).run (get x)
    let comb : List O × Bool → X → List O × Bool := fun a x =>
      if a.2 then (a.1,false) else (a.1 ++ (q x).1,(q x).2)
    have hComb : ∀ a, MeasurableFibers (comb a) := by
      intro a
      cases h : a.2
      · simpa [comb,h,Function.comp_def] using
          ih.comp (fun b => (a.1 ++ b.1,b.2))
      · simpa [comb,h] using MeasurableFibers.const (X := X) (a.1,false)
    have hcase := ((hCall o).select comb hComb).ite ih
      (measurableSet_lt (hGet o) ht)
    convert hcase using 1
    funext x
    by_cases h : get x o < t x
    · cases he : (p x).2 <;>
        (simp only [p] at he; simp [tryChronological,h,run_bind,Program.run,comb,q,he])
    · simp [tryChronological,h]

private theorem eager_measurable
    (call : O → ℝ → Program O ℝ Bool) (t : X → ℝ) (ht : Measurable t)
    (hCall : ∀ o, MeasurableFibers
      (fun x => (call o (get x o)).run (get x))) (os : List O) :
    MeasurableFibers (fun x => (eagerStep call (t x) os).run (get x)) := by
  have hSort := sorted_from_values_measurable get hGet os
  let R := fun (ord : List O) x =>
    (tryChronological call (t x) (ord.map (fun o => (o,get x o)))).run (get x)
  have hR : ∀ ord, MeasurableFibers (R ord) :=
    fun ord => try_measurable_fixed_order get hGet call t ht hCall ord
  have hSel := (hSort.select R hR).comp (fun a => (os ++ a.1,a.2))
  convert hSel using 1
  funext x
  simp only [eagerStep,run_readAll,Function.comp_apply,R]
  have hSortMap := List.map_mergeSort (l := os) (f := fun o => (o,get x o))
    (r := fun i j => decide (get x i ≤ get x j))
    (s := fun a b => decide (a.2 ≤ b.2))
    (by intros; rfl)
  rw [hSortMap]

theorem scanner_measurable (children : O → List O) (fuel : ℕ) (t : X → ℝ)
    (ht : Measurable t) (os : List O) :
    MeasurableFibers (fun x => (scanner children fuel (t x) os).run (get x)) := by
  induction fuel generalizing t os with
  | zero => exact MeasurableFibers.const ([],true)
  | succ k ih =>
    exact eager_measurable get hGet (fun o v => scanner children k v (children o))
      t ht (fun o => ih (fun x => get x o) (hGet o) (children o)) os

theorem eager_book_measurable (children : O → List O) (fuel : ℕ)
    (roots : List (ℝ × List O)) :
    MeasurableFibers (fun x => (book children fuel roots).run (get x)) := by
  induction roots with
  | nil => exact MeasurableFibers.const ([],true)
  | cons r rs ih =>
    let p := fun x => (scanner children fuel r.1 r.2).run (get x)
    let q := fun x => (book children fuel rs).run (get x)
    let comb : List O × Bool → X → List O × Bool := fun a x =>
      if a.2 then (a.1 ++ (q x).1,(q x).2) else (a.1,false)
    have hComb : ∀ a, MeasurableFibers (comb a) := by
      intro a
      cases h : a.2
      · simpa [comb,h] using MeasurableFibers.const (X := X) (a.1,false)
      · simpa [comb,h,Function.comp_def] using
          ih.comp (fun b => (a.1 ++ b.1,b.2))
    have hcase := (scanner_measurable get hGet children fuel (fun _ => r.1)
      measurable_const r.2).select comb hComb
    convert hcase using 1
    funext x
    cases h : (p x).2 <;> simp [book,run_bind,Program.run,comb,h,p,q] at h ⊢

end Scanner

section Decode
variable {O K A : Type*} [DecidableEq O] [DecidableEq K]

/-- Undo the first reads specified by one genuine transcript. Once a
shared type has two addresses, ignore all later reads. -/
def traceInversePerm (kind : O → K) (s : Seen O K) : List O → Equiv.Perm (O ⊕ K)
  | [] => Equiv.refl _
  | o :: os =>
    match s (kind o) with
    | none => (Equiv.swap (Sum.inl o) (Sum.inr (kind o))).trans
        (traceInversePerm kind (remember s (kind o) o) os)
    | some p => if p = o then traceInversePerm kind s os else Equiv.refl _

theorem decode_as_trace_permutation (kind : O → K) (P : Program O ℝ A)
    (s : Seen O K) (x : Tape O K ℝ) :
    decode kind P s x =
      x ∘ traceInversePerm kind s (P.run (fun o => x (.inr (kind o)))).1 := by
  induction P generalizing s with
  | stop a => rfl
  | ask o cont ih =>
    cases h : s (kind o) with
    | none =>
      simp only [decode,h,Program.run,traceInversePerm,Function.comp_def,
        Equiv.trans_apply]
      rw [ih (x (.inr (kind o))) (remember s (kind o) o)]
      rfl
    | some p =>
      by_cases hp : p = o
      · simp [decode,h,hp,Program.run,traceInversePerm,ih]
      · simp [decode,h,hp,Program.run,traceInversePerm]

variable [Fintype O] [Fintype K]

omit [Fintype K] in
theorem decode_measurable_of_trace (kind : O → K) (P : Program O ℝ A)
    (s : Seen O K)
    (hTrace : MeasurableFibers (fun x : Tape O K ℝ =>
      (P.run (fun o => x (.inr (kind o)))).1)) :
    Measurable (decode kind P s) := by
  apply Measurable.of_eval
  intro i B hB
  let trace := fun x : Tape O K ℝ => (P.run (fun o => x (.inr (kind o)))).1
  have he : (fun x => decode kind P s x i) ⁻¹' B =
      ⋃ os : List O, {x | trace x = os} ∩
        ((fun x : Tape O K ℝ => x (traceInversePerm kind s os i)) ⁻¹' B) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq]
    rw [decode_as_trace_permutation]
    change x (traceInversePerm kind s (trace x) i) ∈ B ↔ _
    refine ⟨fun h => ⟨trace x,rfl,h⟩,?_⟩
    rintro ⟨os,ho,hh⟩
    rwa [ho]
  rw [he]
  exact MeasurableSet.iUnion (fun os => (hTrace os).inter
    (hB.preimage (measurable_pi_apply (traceInversePerm kind s os i))))

/-- Transfer with no exogenous measurability hypothesis on the encoder.
A measurable genuine transcript makes the inverse a product symmetry,
and the private event only asks for its own measurable success. -/
theorem continuous_upper_of_measurable_trace (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (kind : O → K) (P : Program O ℝ A) (good : List O × A → Prop)
    (hTrace : MeasurableFibers (fun x : Tape O K ℝ =>
      (P.run (fun o => x (.inr (kind o)))).1))
    (hPriv : MeasurableSet {x : Tape O K ℝ | good (P.run (fun o => x (.inl o)))}) :
    PriorityClockLaw.clockMeasure μ {x : Tape O K ℝ |
      good (P.run (fun o => x (.inr (kind o)))) ∧
        NoConflict kind (P.run (fun o => x (.inr (kind o)))).1}
    ≤ PriorityClockLaw.clockMeasure μ {x : Tape O K ℝ |
      good (P.run (fun o => x (.inl o)))} := by
  have hDec := coordinate_equiv_preserves μ (tapeEquiv kind P (fun _ => none)).symm
    (decode_measurable_of_trace kind P _ hTrace)
    (fun x => ⟨traceInversePerm kind (fun _ => none)
      (P.run (fun o => x (.inr (kind o)))).1,decode_as_trace_permutation kind P _ x⟩)
  rw [← hDec.measure_preimage hPriv.nullMeasurableSet]
  apply measure_mono
  intro x hx
  have he := decode_run_eq_of_noConflict kind P x hx.2
  change good (P.run (fun o => decode kind P (fun _ => none) x (.inl o)))
  rw [he]
  exact hx.1

omit [DecidableEq O] in
theorem frozen_book_measurable {X : Type*} [MeasurableSpace X]
    (get : X → O → ℝ) (hGet : ∀ o, Measurable (fun x => get x o))
    (pins : O → Option ℝ) (children : O → List O) (fuel : ℕ) (roots : List (ℝ × List O)) :
    MeasurableFibers (fun x => (freeze pins (book children fuel roots)).run (get x)) := by
  let get' : X → O → ℝ := fun x o => (pins o).getD (get x o)
  have hg' (o : O) : Measurable (fun x => get' x o) := by
    cases hp : pins o
    · simpa [get',hp] using hGet o
    · simp [get',hp,measurable_const]
  have h := (eager_book_measurable get' hg' children fuel roots).comp
    (fun q => (q.1.filter (fun o => (pins o).isNone),q.2))
  simpa [get',Function.comp_def,run_freeze] using h

/-- The actual finite-depth eager book program with fixed selected core
clock values satisfies the exact continuous upper coupling. -/
theorem atomless_eager_frozen_upper (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (kind : O → K) (pins : K → Option ℝ) (children : O → List O)
    (fuel : ℕ) (roots : List (ℝ × List O)) (good : List O × Bool → Prop) :
    let P := freeze (pins ∘ kind) (book children fuel roots)
    PriorityClockLaw.clockMeasure μ {x : Tape O K ℝ |
      good (P.run (fun o => x (.inr (kind o)))) ∧
        NoConflict kind (P.run (fun o => x (.inr (kind o)))).1}
    ≤ PriorityClockLaw.clockMeasure μ {x : Tape O K ℝ |
      good (P.run (fun o => x (.inl o)))} := by
  dsimp only
  apply continuous_upper_of_measurable_trace μ
  · exact (frozen_book_measurable (fun (x : Tape O K ℝ) o => x (.inr (kind o)))
        (fun o => measurable_pi_apply (Sum.inr (kind o) : O ⊕ K)) (pins ∘ kind) children fuel roots).comp Prod.fst
  · exact (frozen_book_measurable (fun (x : Tape O K ℝ) o => x (.inl o))
        (fun o => measurable_pi_apply (Sum.inl o : O ⊕ K)) (pins ∘ kind) children fuel roots).event good

end Decode

end JSP960.BookJointSurvival.FirstRead


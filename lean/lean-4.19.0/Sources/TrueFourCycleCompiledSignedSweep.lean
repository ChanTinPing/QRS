module

public import TrueFourCycleSignedFirstReadTransfer
public import BookSingleSurvivalEager
@[expose] public section

/-! An exact adaptive program for the first signed three-root brace.
A repeated logical query in the same master array is a reread, not
a new slot even when it occurs in a different sweep. The raw pivot
only affects the Boolean copy selector at one physical type. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
noncomputable section
universe u v w

variable {O : Type u} {Q : Type v} {A : Type w}

def relabelProgram (relabel : O → Q) : Program O ℝ A → Program Q ℝ A
  | .stop a => .stop a
  | .ask o cont => .ask (relabel o) fun x => relabelProgram relabel (cont x)

theorem run_relabelProgram (rel : O → Q) (P : Program O ℝ A) (get : Q → ℝ) :
    (relabelProgram rel P).run get =
      (((P.run (get ∘ rel)).1).map rel,(P.run (get ∘ rel)).2) := by
  induction P with
  | stop a => rfl
  | ask o cont ih =>
    simp only [relabelProgram,Program.run,Function.comp_apply,List.map_cons,
      ih (get (rel o))]

def rawKey {n : ℕ} (kind : O → Fin n) (q : O × Bool) : Fin n × Bool :=
  (kind q.1,q.2)

def logicalPlane (slot : O → Bool) (p : Program O ℝ ℝ) : Program (O × Bool) ℝ ℝ :=
  relabelProgram (fun o => (o,slot o)) p

def hybridSlot {n : ℕ} (kind : O → Fin n) (k : ℕ) (o : O) : Bool :=
  if (kind o).val < k then false else true

def pivotSlot {n : ℕ} (kind : O → Fin n) (pivot : Fin n) (o : O) : Bool :=
  if kind o = pivot then true else false

def compiledActivePassiveBrace {n : ℕ} (kind : O → Fin n) (pivot : Fin n)
    (F G H : Program O ℝ ℝ) : Program (O × Bool) ℝ ℝ :=
  bind (logicalPlane (fun _ => false) F) fun f =>
  bind (logicalPlane (pivotSlot kind pivot) F) fun f' =>
  bind (logicalPlane (hybridSlot kind (pivot.val+1)) G) fun g =>
  bind (logicalPlane (hybridSlot kind pivot.val) G) fun g' =>
  bind (logicalPlane (hybridSlot kind (pivot.val+1)) H) fun h =>
  bind (logicalPlane (hybridSlot kind pivot.val) H) fun h' =>
    .stop ((f-f')*((g-g')*h+g'*(h-h')))

private theorem logicalPlane_outcome {n : ℕ} (kind : O → Fin n)
    (slot : O → Bool) (F : Program O ℝ ℝ) (x : RawTwoTape n) :
    ((logicalPlane slot F).run (x ∘ rawKey kind)).2 =
      (F.run (fun o => x (kind o,slot o))).2 := by
  simp [logicalPlane,run_relabelProgram,rawKey,Function.comp_def]

private theorem full_left_raw {n : ℕ} (kind : O → Fin n) (x : RawTwoTape n) (o : O) :
    x (kind o,false) = hybrid x n (kind o) := by simp [hybrid,(kind o).isLt]

private theorem full_pivot_raw {n : ℕ} (kind : O → Fin n) (i : Fin n)
    (x : RawTwoTape n) (o : O) :
    x (kind o,pivotSlot kind i o) = hybrid (pointSwap i x) n (kind o) := by
  unfold hybrid
  rw [ite_eq_left (kind o).isLt,pointSwap_apply]
  unfold pivotSlot
  by_cases h : kind o = i
  · simp only [h,ite_true,pointSwapIndex,Equiv.swap_apply_left]
  · rw [ite_eq_right h,pointSwapIndex,Equiv.swap_apply_of_ne_of_ne]
    · intro he
      exact h (congrArg Prod.fst he)
    · intro he
      exact h (congrArg Prod.fst he)

theorem compiledActivePassiveBrace_exact {n : ℕ} (kind : O → Fin n) (i : Fin n)
    (F G H : Program O ℝ ℝ) (x : RawTwoTape n) :
    ((compiledActivePassiveBrace kind i F G H).run (x ∘ rawKey kind)).2 =
      activePassiveBrace i (fun y => (F.run (y ∘ kind)).2)
        (fun y => (G.run (y ∘ kind)).2) (fun y => (H.run (y ∘ kind)).2) x := by
  unfold compiledActivePassiveBrace
  simp only [run_bind,logicalPlane_outcome,Program.run]
  simp_rw [full_left_raw kind,full_pivot_raw kind i]
  rfl

/-- A same-address visit in the same raw array remains the exact same
logical address across two distinct sweep programs. A raw type shared
between different arrays is not the same physical key. -/
theorem rawKey_distinct_array {n : ℕ} (kind : O → Fin n) (o p : O)
    (a b : Bool) (h : a ≠ b) : rawKey kind (o,a) ≠ rawKey kind (p,b) :=
  fun he => h (congrArg Prod.snd he)

end
end JSP960.TrueFourCycle

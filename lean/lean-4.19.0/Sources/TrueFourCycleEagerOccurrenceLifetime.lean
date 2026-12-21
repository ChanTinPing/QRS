module

public import TrueFourCycleStoppedProductKernel
public import BookPrivateCavityShapeReplayMass
@[expose] public section

/-! The off-core lifetime of an actual independent eager occurrence
scanner is the first deadly **top-level** clock. Its cutoff is not a
new call, and repeated accesses to the same occurrence therefore
query the same lifetime, not independent draws. Before-mark tests
use weak inequality until a no-tie condition has been established. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival MeasureTheory Set
open scoped ENNReal
noncomputable section

variable {O : Type*}

def earliestDeadly (get : O → ℝ) (kills : O → Bool) (sentinel : ℝ) : List O → ℝ
  | [] => sentinel
  | o::os => if kills o then min (get o) (earliestDeadly get kills sentinel os)
      else earliestDeadly get kills sentinel os

theorem earliestDeadly_cut (get : O → ℝ) (kills : O → Bool)
    (sentinel t : ℝ) (os : List O) :
    t ≤ earliestDeadly get kills sentinel os ↔
      t ≤ sentinel ∧ (∀ o ∈ os, get o < t → kills o=false) := by
  induction os with
  | nil => simp [earliestDeadly]
  | cons o os ih =>
    cases hk : kills o
    · simp [earliestDeadly,hk,ih]
    · simp [earliestDeadly,hk,ih,le_min_iff,not_lt,and_assoc,and_left_comm]

theorem earliestDeadly_clock (get : O → ℝ) (kills : O → Bool)
    (sentinel : ℝ) (os : List O) :
    earliestDeadly get kills sentinel os=sentinel ∨
      ∃ o∈os, earliestDeadly get kills sentinel os=get o := by
  induction os with
  | nil => exact Or.inl rfl
  | cons o os ih =>
    have ht : earliestDeadly get kills sentinel os=sentinel ∨
        ∃ z∈o::os, earliestDeadly get kills sentinel os=get z := by
      rcases ih with hi|⟨z,hz,he⟩
      · exact Or.inl hi
      · exact Or.inr ⟨z,List.mem_cons_of_mem _ hz,he⟩
    cases hk : kills o
    · simpa only [earliestDeadly,hk,Bool.false_eq_true,if_false] using ht
    · rcases le_total (get o) (earliestDeadly get kills sentinel os) with he|he
      · exact Or.inr ⟨o,by simp,by simp [earliestDeadly,hk,min_eq_left he]⟩
      · simpa only [earliestDeadly,hk,if_true,min_eq_right he] using ht

def eagerOccurrenceDeath (children : O → List O) (get : O → ℝ)
    (sentinel : ℝ) (os : List O) : ℕ → ℝ
  | 0 => sentinel
  | k+1 =>
    earliestDeadly get (fun o => ((scanner children k (get o) (children o)).run get).2) sentinel os

theorem eagerOccurrenceDeath_cut (children : O → List O) (get : O → ℝ)
    (sentinel t : ℝ) (os : List O) (k : ℕ) (hT : t ≤ sentinel) :
    ((scanner children k t os).run get).2 = true ↔
      t ≤ eagerOccurrenceDeath children get sentinel os k := by
  cases k with
  | zero => simp [scanner,Program.run,eagerOccurrenceDeath,hT]
  | succ k =>
    rw [scanner_succ_survives_iff,eagerOccurrenceDeath,earliestDeadly_cut]
    simp only [hT,true_and]

theorem eagerOccurrenceDeath_clock (children : O → List O) (get : O → ℝ)
    (sentinel : ℝ) (os : List O) (k : ℕ) :
    eagerOccurrenceDeath children get sentinel os k=sentinel ∨
      ∃ o∈os, eagerOccurrenceDeath children get sentinel os k=get o := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k => apply earliestDeadly_clock

theorem eagerOccurrenceDeath_strict_cut (children : O → List O) (get : O → ℝ)
    (sentinel t : ℝ) (os : List O) (k : ℕ) (hT : t < sentinel)
    (hMark : ∀ o∈os, get o ≠ t) :
    ((scanner children k t os).run get).2 = true ↔
      t < eagerOccurrenceDeath children get sentinel os k := by
  rw [eagerOccurrenceDeath_cut children get sentinel t os k hT.le]
  refine ⟨fun h => h.lt_of_ne ?_,le_of_lt⟩
  intro he
  rcases eagerOccurrenceDeath_clock children get sentinel os k with h'|⟨o,ho,h'⟩
  · exact hT.ne (he.trans h')
  · exact hMark o ho (h'.symm.trans he.symm)

theorem eagerOccurrenceDeath_external_mark (children : O → List O)
    {I : Type*} (key : O → I) (x : I → ℝ) (hX : Function.Injective x)
    (sentinel : ℝ) (mark : I) (os : List O) (k : ℕ)
    (hT : x mark < sentinel) (hExt : ∀ o∈os, key o ≠ mark) :
    ((scanner children k (x mark) os).run (x ∘ key)).2 = true ↔
      x mark < eagerOccurrenceDeath children (x ∘ key) sentinel os k :=
  eagerOccurrenceDeath_strict_cut children (x ∘ key) sentinel _ os k hT
    (fun o ho he => hExt o ho (hX he))

open JSP960.RemovalProcess JSP960.TerminalInvariants
open JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay
open JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookPrivateCavity
open scoped BigOperators

def shapePrivateLifetime {g : Graph} {os : List Offer}
    (F : LabelledPlane PhysicalShapeNode) (B k : ℕ) (sentinel : ℝ)
    (q : ShapeAssayRequest) (get : Address Unit g (trimOffers os F.shapeBan) B → ℝ) : ℝ :=
  let c := rootCall (g:=g) (os:=trimOffers os F.shapeBan) (L:=B) () (requestHostFocus g q)
  eagerOccurrenceDeath (catalog ∘ nextCall) get sentinel (catalog c) k

theorem shape_private_lifetime_cut {g : Graph} {os : List Offer}
    (F : LabelledPlane PhysicalShapeNode) (B k : ℕ) (sentinel t : ℝ)
    (q : ShapeAssayRequest) (get : Address Unit g (trimOffers os F.shapeBan) B → ℝ)
    (h : t ≤ sentinel) :
    ((shapeReplayScanner F B k t q).run get).2 = true ↔
      t ≤ shapePrivateLifetime F B k sentinel q get :=
  eagerOccurrenceDeath_cut _ _ _ _ _ _ h

/-- One independent occurrence tape per *declared assay*; multiple queries
to one assay use its same lifetime and may not be entered as separate
factors. Cutoff marks are fixed for this statement. -/
theorem joint_shape_private_lifetime_law
    {J : Type*} [Fintype J] {g : Graph} {os : List Offer}
    (F : LabelledPlane PhysicalShapeNode) (B k : ℕ) (sentinel : ℝ)
    (q : J → ShapeAssayRequest) (t : J → ℝ) (h : ∀ j,t j≤sentinel) :
    let X := Address Unit g (trimOffers os F.shapeBan) B → ℝ
    let μ : Measure X := Measure.pi (fun _ => clockMeasure)
    (Measure.pi (fun _ : J => μ)) {x : J → X | ∀ j,
      t j ≤ shapePrivateLifetime F B k sentinel (q j) (x j)} =
      ∏ j, callMass
        (rootCall (g:=g) (os:=trimOffers os F.shapeBan) (L:=B) () (requestHostFocus g (q j))) k (t j) := by
  intro X μ
  have he : {x : J → X | ∀ j,t j≤shapePrivateLifetime F B k sentinel (q j) (x j)} =
    Set.univ.pi (fun j => {x : X | ((shapeReplayScanner F B k (t j) (q j)).run x).2 = true}) := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_pi,Set.mem_univ,true_implies]
    exact forall_congr' (fun j => (shape_private_lifetime_cut F B k sentinel (t j) (q j) (x j) (h j)).symm)
  rw [he,Measure.pi_pi]
  exact Finset.prod_congr rfl fun j _ => shapeReplay_probability_eq_callMass F B k (t j) (q j)


end
end JSP960.TrueFourCycle


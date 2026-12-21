module

public import Response.SATGraph.Selection
@[expose] public section

/-!
# Finite posterior cells

Every possible point of a cell, not just almost every point, carries the
same public label. This lets the hole numbering depend on the observation
but never on a choice of the hidden word. Zero-mass cells are not sampled.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {W Y : Type} [Fintype W] [Fintype Y]

def stacked (q : Probe.Law W) {X : W → Type} [∀ w, Fintype (X w)]
    (K : ∀ w, Probe.Law (X w)) : Probe.Law (Σ w, X w) where
  w z := q.w z.1 * (K z.1).w z.2
  nonneg z := mul_nonneg (q.nonneg _) ((K z.1).nonneg _)
  total := by
    rw [Fintype.sum_sigma]
    refine Eq.trans ?_ q.total
    apply sum_congr rfl
    intro w _
    change (∑ z, q.w w * (K w).w z) = q.w w
    rw [← mul_sum,(K w).total,mul_one]

theorem avg_stacked (q : Probe.Law W) {X : W → Type} [∀ w, Fintype (X w)]
    (K : ∀ w, Probe.Law (X w)) (f : (Σ w, X w) → ℝ) :
    avg (stacked q K) f = avg q (fun w => avg (K w) (fun x => f ⟨w,x⟩)) := by
  unfold avg
  rw [Fintype.sum_sigma]
  simp only [stacked,mul_sum,mul_assoc]

abbrev Pos (q : Probe.Law W) := {w // 0 < q.w w}

theorem on_pos (q : Probe.Law W) (f : W → ℝ) :
    ∑ w : Pos q, q.w w * f w = avg q f := by
  rw [← mass_keep q (fun w => 0 < q.w w) f]
  apply avg_congr
  intro w hw
  simp [keep,hw]

def active (q : Probe.Law W) : Probe.Law (Pos q) where
  w x := q.w x.val
  nonneg _ := q.nonneg _
  total := by simpa using on_pos q (fun _ => 1)

theorem avg_active (q : Probe.Law W) (f : W → ℝ) :
    avg (active q) (fun z => f z.val) = avg q f := on_pos q f

variable (q : Probe.Law W) (f : W → Y)

abbrev Seen := Pos (push q f)
def Reads (y : Y) (w : W) : Prop := f w = y

abbrev Cell (y : Seen q f) := {w // Reads f y.val w}

theorem class_mass (y : Y) :
    prob q (keep (fun w => f w = y)) = (push q f).w y := rfl

def inCell (y : Seen q f) : Probe.Law (Cell q f y) :=
  select q (fun w => f w = y.val) (by
    rw [bad,class_mass]
    exact sub_lt_self _ y.property)

theorem cell_avg (g : W → ℝ) :
    avg (active (push q f)) (fun y => avg (inCell q f y) (fun w => g w.val)) = avg q g := by
  let K := fun y => avg (after q (keep (fun w => f w = y))) g
  have hu (y : Seen q f) : avg (inCell q f y) (fun w => g w.val) = K y.val :=
    avg_select _ _
  simp only [hu,avg_active]
  have hm (y : Y) : (push q f).w y * K y =
      avg q (fun w => (keep (fun z => f z = y)).bit w * g w) := by
    rw [← class_mass]
    exact bayes q _ _
  change (∑ y, (push q f).w y * K y) = _
  simp only [hm,← Probe.avg_sum]
  apply congrArg (avg q)
  funext w
  simp [keep]

theorem witness (y : Seen q f) : Nonempty (Cell q f y) := by
  obtain ⟨w,_,hw⟩ := push_support y.property
  exact ⟨w,hw⟩

theorem label_avg (g : Y → W → ℝ) :
    avg (active (push q f)) (fun y => avg (inCell q f y) (fun w => g y.val w.val)) =
      avg q (fun w => g (f w) w) := by
  refine Eq.trans ?_ (cell_avg q f (fun w => g (f w) w))
  apply congrArg (avg _)
  funext y
  apply congrArg (avg _)
  funext w
  rw [show f w.val = y.val from w.property]

end Response.SATGraph

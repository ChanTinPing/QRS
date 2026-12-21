module

public import BookJointSurvivalRawClock
@[expose] public section

/-! Lift the genuine logical invocation path, one selected candidate
from its current deterministic catalog, to the clock cutoff. -/

namespace JSP960.BookJointSurvival
open MeasureTheory Set JSP960.PriorityClockLaw
open scoped ENNReal

variable {I : Type*}

def invocationPath {C O : Type*} (catalog : C → List O) (kind : O → I)
    (next : O → C) (start : C) : List I → Prop
  | [] => True
  | i :: is => ∃ o ∈ catalog start, kind o = i ∧ invocationPath catalog kind next (next o) is

def catalogSlots {C O : Type*} (catalog : C → List O) (kind : O → I)
    (next : O → C) (B : ℕ) : C → Fin B → Option (I × C) :=
  fun c i => (catalog c)[i.val]?.map (fun o => (kind o,next o))

theorem invocation_encodes_walk {C O : Type*} (catalog : C → List O)
    (kind : O → I) (next : O → C) {B : ℕ}
    (hCap : ∀ c, (catalog c).length ≤ B) (start : C) {xs : List I}
    (h : invocationPath catalog kind next start xs) :
    ∃ is : List (Fin B), is.length = xs.length ∧
      rawWalk (catalogSlots catalog kind next B) start is = some xs := by
  induction xs generalizing start with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨o,ho,hx,hTail⟩ := h
    obtain ⟨j,hj,hElem⟩ := List.getElem_of_mem ho
    let slot : Fin B := ⟨j,hj.trans_le (hCap start)⟩
    obtain ⟨is,hLen,hWalk⟩ := ih (next o) hTail
    refine ⟨slot :: is,by simp [hLen],?_⟩
    have hs : catalogSlots catalog kind next B start slot = some (kind o,next o) := by
      simp [catalogSlots,slot,List.getElem?_eq_getElem hj,hElem]
    simp [rawWalk,hs,hWalk,hx]

theorem catalog_invocation_raw_depth_bound [Fintype I]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {C O : Type*} (catalog : C → List O) (kind : O → I) (next : O → C)
    {r B : ℕ} (roots : Fin r → C) (hCap : ∀ c, (catalog c).length ≤ B) (d : ℕ) :
    clockMeasure μ {x : I → ℝ | ∃ j : Fin r, ∃ xs : List I,
      xs.length = d ∧ invocationPath catalog kind next (roots j) xs ∧
      xs.Pairwise (fun i k => x k < x i)} ≤
      ((r*B^d : ℕ) : ℝ≥0∞) * (d.factorial : ℝ≥0∞)⁻¹ := by
  apply (measure_mono ?_).trans
    (static_walk_raw_depth_bound μ roots (catalogSlots catalog kind next B) d)
  intro x hx
  obtain ⟨j,xs,hL,hI,hOrder⟩ := hx
  obtain ⟨is,hLen,hWalk⟩ := invocation_encodes_walk catalog kind next hCap (roots j) hI
  exact ⟨j,is,xs,hLen.trans hL,hWalk,hOrder⟩

end JSP960.BookJointSurvival


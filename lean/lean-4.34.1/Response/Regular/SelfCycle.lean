module

public import Response.Regular.SelfTargetBound
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.SelfClass

variable {W V : Type} [DecidableEq W] [Fintype V] (src : W → V) (R : W → W → Prop)
    (U : Finset W) (q : W → W)

def cyclic := U.filter fun i => src i ∈ branch src R U q i

omit [DecidableEq W] in
theorem region_mono {A B : Finset W} (sub : A ⊆ B) (v) :
    region src R A q v ⊆ region src R B q v := by
  intro u h
  exact (mem_filter.mp h).2 _ (origin _ _ _ _ _) fun i hi e => hop _ _ _ _ (sub hi) e

theorem cycle_active {i} (h : i ∈ cyclic src R U q) : R i (q i) := by
  have t := (mem_filter.mp h).2
  unfold branch at t
  split at t
  · assumption
  · simp at t

theorem cycle_step (turn : Function.Involutive q) (free : ∀ i ∈ U, q i ≠ i)
    {i} (h : i ∈ cyclic src R U q) :
    ∃ j ∈ cyclic src R U q, src (q i) = src j ∧ j ≠ q i := by
  obtain ⟨hi,e⟩ := mem_filter.mp h
  by_cases z : src (q i) = src i
  · exact ⟨i,h,z,(free i hi).symm⟩
  have a := cycle_active src R U q h
  rw [branch,ite_eq_left a] at e
  have m := cover src R (rest U i (q i)) q turn (src (q i)) e
  obtain ⟨j,hj,b⟩ := mem_biUnion.mp ((mem_insert.mp m).resolve_left (Ne.symm z))
  obtain ⟨d,w⟩ := mem_filter.mp hj
  obtain ⟨l,d'⟩ := mem_erase.mp d
  obtain ⟨p,g⟩ := mem_erase.mp d'
  refine ⟨j,mem_filter.mpr ⟨g,?_⟩,w.symm,l⟩
  unfold branch at b ⊢
  split at b
  next r =>
    rw [ite_eq_left r,w]
    have sub : rest (rest U i (q i)) j (q j) ⊆ rest U j (q j) :=
      erase_subset_erase _ (erase_subset_erase _ ((erase_subset _ _).trans (erase_subset _ _)))
    have t : i ∈ rest U j (q j) := mem_erase.mpr
      ⟨fun e => l ((turn j).symm.trans (congrArg q e.symm)),mem_erase.mpr ⟨p.symm,hi⟩⟩
    exact hop src R _ q t a (region_mono src R q sub _ b)
  next => simp at b

end Response.Regular.SelfClass

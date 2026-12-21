module

public import Response.Regular.SelfSupported
@[expose] public section

open Finset Equiv Response.Regular.SelfClass
open scoped Classical
noncomputable section
namespace Response.Regular.Repair

variable {W V : Type} [DecidableEq W] [Fintype V]

def quiet (src : W → V) (R : W → W → Prop) (U : Finset W) (q : W → W) (x : V) :=
  ∀ a ∈ U, src a = x → ¬ R a (q a)

def reserve (src : W → V) (R : W → W → Prop) (U : Finset W) (q : W → W) :=
  U.filter fun j => quiet src R U q (src j) ∧ quiet src R U q (src (q j))

def switched (q : W → W) (i j : W) := swap (q i) j ∘ q ∘ swap (q i) j

structure Move (src : W → V) (R : W → W → Prop) (U : Finset W)
    (q : W → W) (i j : W) : Prop where
  turn : Function.Involutive q
  free : ∀ a ∈ U, q a ≠ a
  stays : ∀ a ∈ U, q a ∈ U
  rev : ∀ a ∈ U, R a (q a) → R (q a) a
  same : ∀ a b, src a = src b → R a b
  old : i ∈ cyclic src R U q
  spare : j ∈ reserve src R U q

namespace Move
variable {src : W → V} {R : W → W → Prop} {U : Finset W} {q : W → W} {i j : W}
    (m : Move src R U q i j)

include m

theorem im : i ∈ U := (mem_filter.mp m.old).1
theorem jm : j ∈ U := (mem_filter.mp m.spare).1
theorem cold : quiet src R U q (src j) := (mem_filter.mp m.spare).2.1
theorem cold' : quiet src R U q (src (q j)) := (mem_filter.mp m.spare).2.2
theorem active : R i (q i) := cycle_active _ _ _ _ m.old
theorem other : R (q i) (q (q i)) := by rw [m.turn]; exact m.rev i m.im m.active

theorem away : src j ≠ src (q j) :=
  fun e => m.cold j m.jm rfl (m.same j (q j) e)

theorem disjoint (a : W) (ha : a ∈ U) (t : R a (q a)) :
    src a ≠ src j ∧ src a ≠ src (q j) :=
  ⟨fun h => m.cold _ ha h t,fun h => m.cold' _ ha h t⟩

theorem distinct : i ≠ j ∧ i ≠ q j ∧ q i ≠ j ∧ q i ≠ q j :=
  ⟨fun h => (m.disjoint i m.im m.active).1 (congrArg src h),
    fun h => (m.disjoint i m.im m.active).2 (congrArg src h),
    fun h => (m.disjoint (q i) (m.stays i m.im) m.other).1 (congrArg src h),
    fun h => (m.disjoint (q i) (m.stays i m.im) m.other).2 (congrArg src h)⟩

theorem turn' : Function.Involutive (switched q i j) := by
  intro a
  simp only [switched,Function.comp_apply,swap_apply_self]
  rw [m.turn _,swap_apply_self]

theorem left : switched q i j i = j := by
  rw [switched,Function.comp_apply,Function.comp_apply,
    swap_apply_of_ne_of_ne (m.free i m.im).symm m.distinct.1,swap_apply_left]

theorem right : switched q i j (q i) = q j := by
  rw [switched,Function.comp_apply,Function.comp_apply,swap_apply_left,
    swap_apply_of_ne_of_ne m.distinct.2.2.2.symm (m.free j m.jm)]

theorem left' : switched q i j j = i := by
  have e := m.turn' i
  rwa [m.left] at e
theorem right' : switched q i j (q j) = q i := by
  have e := m.turn' (q i)
  rwa [m.right] at e

theorem fixed {a : W} (ai : a ≠ i) (ai' : a ≠ q i) (aj : a ≠ j) (aj' : a ≠ q j) :
    switched q i j a = q a := by
  rw [switched,Function.comp_apply,Function.comp_apply,swap_apply_of_ne_of_ne ai' aj,
    swap_apply_of_ne_of_ne (fun h => ai (m.turn.injective h))
      (fun h => aj' ((m.turn a).symm.trans (congrArg q h)))]

end Move
end Response.Regular.Repair

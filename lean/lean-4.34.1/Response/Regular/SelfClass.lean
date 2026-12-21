module

public import Response.Regular.TapeSwitch
@[expose] public section

open Finset Equiv
open scoped Classical
noncomputable section
namespace Response.Regular

/-- Symmetry of one class of sockets paired among themselves.
The underlying outcomes may contain arbitrary further data. -/
structure SelfClass {W Ω : Type} [DecidableEq W] (U : Finset W) (t : Finset Ω)
    (r : Ω → W → W) where
  turn : ∀ ω ∈ t, Function.Involutive (r ω)
  free : ∀ ω ∈ t, ∀ i ∈ U, r ω i ≠ i
  stays : ∀ ω ∈ t, ∀ i ∈ U, r ω i ∈ U
  sw : W → W → Ω → Ω
  twice : ∀ a ∈ U, ∀ b ∈ U, Function.Involutive (sw a b)
  into : ∀ a ∈ U, ∀ b ∈ U, ∀ ω ∈ t, sw a b ω ∈ t
  action : ∀ a ∈ U, ∀ b ∈ U, ∀ ω ∈ t, r (sw a b ω) = swap a b ∘ r ω ∘ swap a b

namespace SelfClass

variable {W Ω : Type} [DecidableEq W] {U : Finset W} {t : Finset Ω} {r : Ω → W → W}

def score (U : Finset W) (f : W → W → ℝ) (q : W → W) := ∑ i ∈ U, f i (q i)

def target (U : Finset W) (f : W → W → ℝ) :=
  (∑ i ∈ U, ∑ j ∈ U.erase i, f i j)/((U.card:ℝ)-1)

def Growth (D : SelfClass U t r) (F : Ω → ℝ) (c : ℝ) :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ ω ∈ t, F (D.sw a b ω) ≤ F ω + c

theorem step (D : SelfClass U t r) {F : Ω → ℝ} {c : ℝ} (h : D.Growth F c)
    {i a b : W} (ha : a ∈ U.erase i) (hb : b ∈ U.erase i) :
    (∑ ω ∈ t, if r ω i = b then F ω else 0) ≤
      ∑ ω ∈ t, if r ω i = a then F ω+c else 0 := by
  obtain ⟨na,ma⟩ := mem_erase.mp ha
  obtain ⟨nb,mb⟩ := mem_erase.mp hb
  have inv := D.twice a ma b mb
  have into := D.into a ma b mb
  have e : (∑ ω ∈ t, if r ω i = b then F ω else 0) =
      ∑ ω ∈ t, if r ω i = a then F (D.sw a b ω) else 0 := by
    symm
    refine sum_bij (fun ω _ => D.sw a b ω) into (fun _ _ _ _ eq => inv.injective eq)
      (fun ω hw => ⟨_,into ω hw,inv ω⟩) ?_
    intro ω hw
    have q : r (D.sw a b ω) i = b ↔ r ω i = a := by
      rw [D.action a ma b mb ω hw,Function.comp_apply,Function.comp_apply,
        swap_apply_of_ne_of_ne na.symm nb.symm]
      exact (swap a b).eq_symm_apply.symm.trans (by simp)
    exact if_congr q.symm rfl rfl
  rw [e]
  refine sum_le_sum fun ω hw => ?_
  split
  · exact h a ma b mb ω hw
  · exact le_rfl

end SelfClass
end Response.Regular

module

public import Response.Regular.RepairProject
@[expose] public section

open Finset Response.Regular.SelfClass
open scoped Classical
noncomputable section
namespace Response.Regular.Repair

variable {W V : Type} [DecidableEq W] [Fintype V] {src : W → V}
    {R : W → W → Prop} {U : Finset W} {q : W → W} {i j : W}

def mass (src : W → V) (R : W → W → Prop) (U : Finset W) (q : W → W) :=
  ∑ x, ((region src R U q x).card:ℝ)

namespace Move
variable (m : Move src R U q i j)

include m

theorem mass_step : mass src R U (switched q i j) ≤ mass src R U q + 4*Fintype.card V := by
  let N := (Fintype.card V:ℝ)
  let f (z : V) := ((region src R U q z).card:ℝ)
  let g (z : V) := ((region src R U (switched q i j) z).card:ℝ)
  have p (z) : g z ≤ f z + 2 + (if z = src j then N else 0) +
      (if z = src (q j) then N else 0) := by
    have top : g z ≤ N := Nat.cast_le.mpr (card_le_univ _)
    have nn : 0 ≤ f z := by unfold f; positivity
    have hn : 0 ≤ N := by unfold N; positivity
    split
    · split <;> linarith
    next a =>
      split
      · linarith
      next b =>
        have sub : region src R U (switched q i j) z ⊆
            insert (src j) (insert (src (q j)) (region src R U q z)) := by
          intro v hv
          have t := m.projected Subset.rfl hv
          simp only [retract,a,b,↓reduceIte] at t
          by_cases h : v = src j
          · exact mem_insert.mpr (.inl h)
          by_cases e : v = src (q j)
          · exact mem_insert_of_mem (mem_insert.mpr (.inl e))
          simp only [h,e,↓reduceIte] at t
          exact mem_insert_of_mem (mem_insert_of_mem t)
        have z0 := (card_le_card sub).trans
          ((card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1))
        rw [add_zero,add_zero]
        unfold g f
        rw [show (2:ℝ) = 1+1 by norm_num,← add_assoc]
        exact_mod_cast z0
  have t := sum_le_sum (s:=univ) fun z _ => p z
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,sum_ite_eq',
    mem_univ,↓reduceIte] at t
  exact t.trans_eq (by unfold N mass f; ring)

end Move
end Response.Regular.Repair

module

public import Response.Regular.SelfClass
@[expose] public section

open Finset Equiv
open scoped Classical
noncomputable section
namespace Response.Regular.SelfClass

variable {W Ω : Type} [DecidableEq W] {U : Finset W} {t : Finset Ω} {r : Ω → W → W}

theorem growth (D : SelfClass U t r) (f : W → W → ℝ)
    (hf : ∀ i j, f i j ∈ Set.Icc (0:ℝ) 1) :
    D.Growth (fun ω => score U f (r ω)) 4 := by
  intro a ma b mb ω hw
  let S : Finset W := {a,b,r ω a,r ω b}
  have bound : S.card ≤ 4 := by
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  have diff (i : W) :
      f i (r (D.sw a b ω) i) ≤ f i (r ω i) + if i ∈ S then 1 else 0 := by
    split
    · exact (hf _ _).2.trans (le_add_of_nonneg_left (hf _ _).1)
    · rename_i h
      simp only [S,mem_insert,mem_singleton,not_or] at h
      have ne (v) (l : i ≠ r ω v) : r ω i ≠ v :=
        fun e => l (((D.turn ω hw) i).symm.trans (congrArg (r ω) e))
      rw [D.action a ma b mb ω hw,Function.comp_apply,Function.comp_apply,
        swap_apply_of_ne_of_ne h.1 h.2.1,swap_apply_of_ne_of_ne
          (ne _ h.2.2.1) (ne _ h.2.2.2),add_zero]
  have e := sum_le_sum (s:=U) fun i _ => diff i
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at e
  refine e.trans (add_le_add le_rfl ?_)
  exact_mod_cast (card_le_card (show U.filter (· ∈ S) ⊆ S from
    fun _ hi => (mem_filter.mp hi).2)).trans bound

end Response.Regular.SelfClass

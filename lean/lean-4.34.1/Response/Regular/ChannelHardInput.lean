module

public import Response.Regular.ChannelRates
@[expose] public section

open Finset Matrix Response.Regular.Slot.Read
noncomputable section
namespace Response.Regular.Channel
variable {C : Type} [Fintype C] [DecidableEq C] {n d : ℕ} {p : ℝ}

theorem input_hard (p : ℝ) (i j : C) (n : ℕ) :
    (∑ x : Fin n → Option C, if gives (oneTail (some i) x) (some j) then
      wordMass (plantedLetter C p) x else 0) = if i = j then 0 else
        oneMiss p (Fintype.card C) n + twoMissing p (Fintype.card C) n := by
  by_cases ne : i = j
  · subst j
    simp [gives_pair]
  have u := only_missing (plantedLetter C p) (letter_unit p) (hardSet C) (hard_equal p) n
    (a:=some j) (by simp [hardSet])
  rw [hard_card] at u
  rw [ite_eq_right ne,oneMiss,← u,← specified p n j i (Ne.symm ne),← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases z : absent (hardSet C) x = {some j}
  · have t : absent (hardSet C) x ≠ {some j,some i} := by
      intro h
      rw [z] at h
      have := congrArg Finset.card h
      simp [Ne.symm ne] at this
    rw [z] at t
    simp [gives_pair,t,z,Ne.symm ne]
  simp [gives_pair,z,Ne.symm ne]

end Response.Regular.Channel

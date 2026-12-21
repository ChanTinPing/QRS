module

public import Response.Regular.TwoMissing
public import Mathlib.Data.Nat.Choose.Cast
@[expose] public section

noncomputable section
namespace Response.Regular

def switchRate (p : ℝ) (k d : ℕ) := twoMissing p k d / Y p k d

theorem switch_bound {p : ℝ} {k d : ℕ} (hk : 2 ≤ k) (hp : 0 ≤ p) (sm : k*p ≤ 1)
    (hy : 0 < Y p k d) :
    0 ≤ switchRate p k d ∧ switchRate p k d ≤ 2/(k*((k:ℝ)-1)) := by
  let w := plantedLetter (Fin k) p
  have nn (a) : 0 ≤ w a := by
    cases a
    · simpa [w,plantedLetter] using sub_nonneg.mpr sm
    · exact hp
  have ub := missing_pair_bound w nn (letter_unit p) (hardSet (Fin k)) (hard_equal p) d
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  have ne : some a ≠ some b := by simp [a,b,Fin.ext_iff]
  have e := exactly_two_missing w (letter_unit p) (hardSet (Fin k)) (hard_equal p) d
    (by simp [hardSet]) (by simp [hardSet]) ne
  rw [hard_card,Fintype.card_fin,Nat.cast_choose_two] at ub
  rw [hard_card,Fintype.card_fin] at e
  unfold switchRate
  constructor
  · apply div_nonneg _ hy.le
    rw [← e]
    refine Finset.sum_nonneg fun x _ => ?_
    split
    · exact Finset.prod_nonneg fun i _ => nn _
    · exact le_rfl
  · have sk : (2:ℝ) ≤ k := by exact_mod_cast hk
    rw [div_le_div_iff₀ hy (mul_pos (by linarith) (by linarith))]
    linarith

end Response.Regular

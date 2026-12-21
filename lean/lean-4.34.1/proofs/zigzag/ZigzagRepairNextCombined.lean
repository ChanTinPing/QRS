module

public import ZigzagRepairNextMidRange
public import ZigzagRepairNextTailRange
@[expose] public section

/-! The full three-range bound. A common-class extraction pays for
its multiplicity among all subsets of the first partition. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

variable {P T : Finset (Block n)} {upper : Bool} {d : ℝ} {H : ℕ}

def discount (x : ℝ) (b : ℕ) := exp (-0.007 * (x / (16*b)))
def longFactor (P : Finset (Block n)) (b H : ℕ) (d : ℝ) :=
  (2:ℝ)^H * discount (points P) b + exp (-2.1*d) / expectedPartitions b P

theorem longFactor_pos (P : Finset (Block n)) (b H : ℕ) (d : ℝ) :
    0 < longFactor P b H d :=
  add_pos (mul_pos (by positivity) (exp_pos _)) (div_pos (exp_pos _) (expectedPartitions_pos _ _))

theorem Profile.combined (pr : Profile P b upper) (w : Wide b (points P))
    (sub : T ⊆ P) (large : (points P:ℝ) ≤ 16*b*points T)
    (dist : d ≤ points (P \ T)) (H : ℕ) :
    (P.card.choose T.card:ℝ) * (2:ℝ)^(min H (P \ T).card) *
      (expectedPartitions b (P \ T) / expectedPartitions b P) ≤ longFactor P b H d := by
  let R := P \ T
  have ep := expectedPartitions_pos b P
  have er := expectedPartitions_pos b R
  have choose : 0 < (P.card.choose T.card:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (card_le_card sub))
  have count : P.card.choose T.card = P.card.choose R.card := by
    unfold R
    rw [card_sdiff_of_subset sub,Nat.choose_symm (card_le_card sub)]
  have unit : (1:ℝ) ≤ 2 := by norm_num
  have loss : 0 ≤ (R.card:ℝ) * log 2 := mul_nonneg (by positivity) (log_nonneg unit)
  have small : 0 ≤ (2:ℝ)^H * discount (points P) b := mul_nonneg (by positivity) (exp_pos _).le
  have near : 0 ≤ exp (-2.1*d) / expectedPartitions b P := (div_pos (exp_pos _) ep).le
  rcases le_total (128*(points R:ℝ)) (points P) with s|s
  · refine le_trans ?_ (le_add_of_nonneg_left small)
    rw [←mul_div_assoc,div_le_div_iff_of_pos_right ep,count]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ unit (min_le_right H R.card)) (by positivity)) er.le).trans ?_
    rw [←count,←log_le_log_iff (by positivity) (exp_pos _),log_exp,
      log_mul (by positivity) er.ne',log_mul choose.ne' (by positivity),log_pow,count]
    have l := pr.near w (T:=R) sdiff_subset s
    change d ≤ points R at dist
    linarith only [l,dist]
  refine le_trans ?_ (le_add_of_nonneg_right near)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ unit (min_le_left H R.card)) choose.le) (div_pos er ep).le).trans ?_
  rw [mul_comm (P.card.choose T.card:ℝ) ((2:ℝ)^H),mul_assoc,mul_le_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^H)]
  rw [discount,←log_le_log_iff (mul_pos choose (div_pos er ep)) (exp_pos _),
    log_mul choose.ne' (div_pos er ep).ne',log_div er.ne' ep.ne',log_exp]
  have bp : 0 < 16*(b:ℝ) := by have := zero_lt_one.trans_le w.pos; positivity
  have q : (points P:ℝ) / (16*b) ≤ points T := (div_le_iff₀ bp).mpr (by rw [mul_comm]; exact large)
  rcases le_total (points P:ℝ) (2*(points R:ℝ)) with a|a
  · have l := pr.mid w sub large a
    unfold R at *
    linarith only [l,q,Nat.cast_nonneg (α:=ℝ) (points T)]
  · have l := pr.far w (T:=R) sdiff_subset s a
    have le : (points T:ℝ) ≤ points P := Nat.cast_le.mpr (points_mono sub)
    rw [count]
    linarith only [l,loss,q,le]

#print axioms Profile.combined
end Witness

end Response.Zigzag.Replica.FibreRepair

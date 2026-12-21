module

public import ZigzagRepairNextWide
@[expose] public section

/-! Uniform residual estimate down to the very last class. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

variable {P T : Finset (Block n)} {upper : Bool}
variable {x y : ℝ}

theorem Profile.remainder (pr : Profile P b upper) (w : Wide b (points P))
    (h : T ⊆ P) (hy : 0 < points T) :
    log (P.card.choose T.card:ℝ) + log (expectedPartitions b T) + T.card * log 2 ≤
      0.499 * (points T * log ((points T:ℝ)/points P)) + 0.311 * points T := by
  have xp : 0 < (points P:ℝ) := Nat.cast_pos.mpr pr.pos
  have yp : 0 < (points T:ℝ) := Nat.cast_pos.mpr hy
  have bp := zero_lt_one.trans_le w.pos
  have left := block_share (P:=T) (b:=b) (fun _ ha => pr.low _ (h ha))
  have t : T.Nonempty := by
    by_contra! e
    simp [e,points] at hy
  have yb : (b:ℝ) ≤ 2*points T := by
    refine le_trans ?_ left
    exact le_mul_of_one_le_left bp.le (by exact_mod_cast card_pos.mpr t)
  have cost := w.end_cost (card_le_card h) (block_share pr.low) left xp yp
    (Nat.cast_le.mpr (points_mono h)) yb
  have u := expected_upper (P:=T) (b:=b) (fun _ ha => pr.cap _ (h ha)) xp hy
    (show 0 < (points T:ℝ)/(b:ℝ)^2 by positivity)
  have l := pr.bill_lower h hy (Nat.cast_pos.mp bp)
  linarith only [cost,u,l,mul_le_mul_of_nonneg_left log_tail yp.le]

theorem Profile.near (pr : Profile P b upper) (w : Wide b (points P))
    (h : T ⊆ P) (small : 128*(points T:ℝ) ≤ points P) :
    log (P.card.choose T.card:ℝ) + log (expectedPartitions b T) + T.card * log 2 ≤
      -2.1 * (points T:ℝ) := by
  have xp : 0 < (points P:ℝ) := Nat.cast_pos.mpr pr.pos
  rcases Nat.eq_zero_or_pos (points T) with e|hy
  · have left := block_share (P:=T) (b:=b) (fun _ ha => pr.low _ (h ha))
    rw [e,Nat.cast_zero,mul_zero] at left
    have q : (T.card:ℝ) ≤ 0 := by
      apply (mul_le_mul_iff_left₀ (zero_lt_one.trans_le w.pos)).mp
      simpa only [zero_mul] using left
    have : T = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (by exact_mod_cast q))
    subst T
    simp [points,expectedPartitions,blockFactor,sizeFactor,classes]
  have yp : 0 < (points T:ℝ) := Nat.cast_pos.mpr hy
  have lt := (log_le_log (div_pos yp xp)
    ((div_le_iff₀ xp).mpr (show (points T:ℝ) ≤ 1/128*points P by linarith only [small]))).trans log_cut
  linarith only [pr.remainder w h hy,yp,mul_le_mul_of_nonneg_left lt yp.le]

theorem Profile.far (pr : Profile P b upper) (w : Wide b (points P))
    (h : T ⊆ P) (lo : (points P:ℝ) ≤ 128*points T)
    (hi : 2*(points T:ℝ) ≤ points P) :
    log (P.card.choose T.card:ℝ) + log (expectedPartitions b T) + T.card * log 2 -
      log (expectedPartitions b P) ≤ -0.007 * (points P:ℝ) := by
  have xp : 0 < (points P:ℝ) := Nat.cast_pos.mpr pr.pos
  have yp : 0 < (points T:ℝ) := by linarith only [xp,lo]
  have s := residual_secant (t:=(points T:ℝ)/points P)
    ((le_div_iff₀ xp).mpr (by linarith only [lo]))
    ((div_le_iff₀ xp).mpr (by linarith only [hi]))
  have q := mul_le_mul_of_nonneg_left s xp.le
  simp only [mul_add,←mul_assoc] at q
  have r : (points P:ℝ)*0.499*(points T/points P) = 0.499*points T := by field_simp
  have t : (points P:ℝ)*0.311*(points T/points P) = 0.311*points T := by field_simp
  rw [r,t] at q
  linarith only [q,pr.remainder w h (Nat.cast_pos.mp yp),pr.mean]

#print axioms Profile.far
#print axioms Profile.near
end Witness

end Response.Zigzag.Replica.FibreRepair

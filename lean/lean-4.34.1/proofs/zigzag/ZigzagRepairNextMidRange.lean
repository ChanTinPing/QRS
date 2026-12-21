module

public import ZigzagRepairNextWide
@[expose] public section

/-! The first range of the overlap estimate, where at most half
of all vertices lie in the common classes. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

variable {P T : Finset (Block n)} {upper : Bool}
variable {x y h r : ℝ}

theorem scaled_middle (upper : Bool) (xp : 0 < x) (sum : y+h=x) (lo : x ≤ 2*y)
    (hp : 0 ≤ h) (rh : r ≤ h) (rx : r ≤ capShare upper*x) :
    y*log (y/x) + capSlope upper*h - 0.34*(h-r) ≤ -0.012*h := by
  have e : y/x + h/x = 1 := by rw [←add_div,sum,div_self xp.ne']
  have s := middle_secant (w:=r/x) upper e
    ((le_div_iff₀ xp).mpr (by linarith only [lo])) (by rw [div_le_one xp]; linarith only [hp,sum])
    ((div_le_div_iff_of_pos_right xp).mpr rh) ((div_le_iff₀ xp).mpr rx)
  field_simp at s
  linarith only [s]

theorem Profile.mid (pr : Profile P b upper) (w : Wide b (points P))
    (h : T ⊆ P) (large : (points P:ℝ) ≤ 16*b*points T)
    (lo : (points P:ℝ) ≤ 2*points (P \ T)) :
    log (P.card.choose T.card:ℝ) + log (expectedPartitions b (P \ T)) -
      log (expectedPartitions b P) ≤ -0.010 * (points T:ℝ) := by
  have xp : 0 < (points P:ℝ) := Nat.cast_pos.mpr pr.pos
  have yp : 0 < points (P \ T) := Nat.cast_pos.mp (show 0 < (points (P \ T):ℝ) by linarith only [xp,lo])
  have left := block_share (P:=T) (b:=b) (fun _ ha => pr.low _ (h ha))
  have cost := w.mid_cost (card_le_card h) (block_share pr.low) left (by positivity) large
  have hp : P.card ≤ points P := by
    have hb : 0 < b := Nat.cast_pos.mp (zero_lt_one.trans_le w.pos)
    have s (A : Block n) (ha : A ∈ P) : 1 ≤ A.card := by have := pr.low _ ha; omega
    simpa only [points,sum_const,Nat.nsmul_eq_mul,mul_one] using sum_le_sum s
  have d := expected_difference h rfl xp yp b (fun _ ha => pr.cap _ (h ha)) hp
  have eq : (points (P \ T):ℝ) + points T = points P := by rw [←Nat.cast_add,points_split h]
  have m := scaled_middle (r:=points (classes T b)) upper xp eq lo (by positivity)
    (Nat.cast_le.mpr (points_mono (filter_subset _ _))) (pr.share_bound h)
  linarith only [m,cost,d,pr.slope_bound h]

#print axioms Profile.mid
end Witness

end Response.Zigzag.Replica.FibreRepair

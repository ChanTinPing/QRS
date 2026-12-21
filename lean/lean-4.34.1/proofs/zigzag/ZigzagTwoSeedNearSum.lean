module

public import ZigzagTwoSeedNear
public import Mathlib.Algebra.Order.Ring.GeomSum
@[expose] public section

/-! Summing the outside and less-used exclusive counts for the near
two-seed range. The outside sum is geometric and the exclusive sum has
only a logarithmic-scale cost. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

variable {n b : ℕ}

def nearSeedRatio (n b : ℕ) : ℝ :=
  (b:ℝ)*n/(2:ℝ)^((9/10:ℝ)*b-1/2)

def exclusiveBudget (b : ℕ) : ℝ := (b+1:ℝ)*exp ((log b)^2/log 2)

private theorem outside_pair_rate {b r : ℕ} (h : 5*r ≤ b) :
    (r:ℝ)*((9/10:ℝ)*b-1/2) ≤ (b.choose 2 - (b-r).choose 2:ℕ) := by
  have hr : r ≤ b := by omega
  rw [Nat.cast_sub (Nat.choose_mono 2 (Nat.sub_le b r)),Nat.cast_choose_two,Nat.cast_choose_two,Nat.cast_sub hr]
  have hb : (5:ℝ)*r ≤ b := by exact_mod_cast h
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (sub_nonneg.mpr hb)]

private theorem side_rate {b l : ℕ} (hb : 0 < b) :
    (b:ℝ)^(2*l)/(2:ℝ)^(l^2) ≤ exp ((log b)^2/log 2) := by
  have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  have logtwo : 0 < log 2 := base_pos
  conv_lhs => rw [← exp_log bp,← exp_log (by norm_num : (0:ℝ) < 2),← exp_natCast_mul,← exp_natCast_mul,← exp_sub]
  apply exp_le_exp.mpr
  rw [le_div_iff₀ logtwo]
  push_cast
  nlinarith only [sq_nonneg ((l:ℝ)*log 2-log b)]

theorem nearSeedSlice_tilted (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) {zmax η : ℝ} (zbound : ∀ s, z s ≤ zmax) (hη : 0 ≤ η)
    (field : ∀ e ∈ ER.pairs n, |θ e| ≤ η) (s t : Label n b) {r l : ℕ} (hb : 0 < b) (hr : 5*r ≤ b) :
    (∑ u ∈ (nearSeedSlice s t r l).filter (fun u => retained R u ∧
        (seedRight s t u).card ≤ (seedLeft s t u).card), tiltedThird R θ z s t u) ≤
      (2*exp (η*b.choose 2)*zmax)*nearSeedRatio n b^r*exp ((log b)^2/log 2) := by
  let C := 2*exp (η*b.choose 2)*zmax
  let d := b.choose 2-(b-r).choose 2+l^2
  have znn := (nn s).trans (zbound s)
  have Cnn : 0 ≤ C := by unfold C; positivity
  have hcnt : ((nearSeedSlice s t r l).filter (fun u => retained R u ∧
      (seedRight s t u).card ≤ (seedLeft s t u).card)).card ≤ b^(r+2*l)*n^r :=
    (card_le_card (filter_subset _ _)).trans (nearSeedSlice_card s t r l)
  have bound : ∀ u ∈ (nearSeedSlice s t r l).filter (fun u => retained R u ∧
      (seedRight s t u).card ≤ (seedLeft s t u).card), tiltedThird R θ z s t u ≤ C/(2:ℝ)^d := by
    intro u hu
    obtain ⟨inc,ret,orient⟩ := mem_filter.mp hu
    obtain ⟨hs,ht⟩ := (mem_filter.mp inc).2
    simpa only [C,d,hs,ht] using tiltedThird_le_near R θ z nn zbound hη field ret orient
  refine (sum_le_sum bound).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (show (_:ℝ) ≤ ((b^(r+2*l)*n^r:ℕ):ℝ) from Nat.cast_le.mpr hcnt)
    (by positivity)).trans ?_
  have out := outside_pair_rate hr
  have denom_le : ((2:ℝ)^((9/10:ℝ)*b-1/2))^r ≤ (2:ℝ)^(b.choose 2-(b-r).choose 2:ℕ) := by
    rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), ← Real.rpow_natCast,mul_comm]
    exact rpow_le_rpow_of_exponent_le (by norm_num) out
  have first : (b:ℝ)^r*(n:ℝ)^r/(2:ℝ)^(b.choose 2-(b-r).choose 2:ℕ) ≤ nearSeedRatio n b^r := by
    rw [nearSeedRatio,div_pow,mul_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) denom_le
  have middle := mul_le_mul first (side_rate (l:=l) hb) (by positivity) (by unfold nearSeedRatio; positivity)
  calc
    _ = C * ((b:ℝ)^r*(n:ℝ)^r/(2:ℝ)^(b.choose 2-(b-r).choose 2:ℕ) *
        ((b:ℝ)^(2*l)/(2:ℝ)^(l^2))) := by
      unfold d
      simp only [Nat.cast_mul,Nat.cast_pow,pow_add]
      ring
    _ ≤ C*(nearSeedRatio n b^r*exp ((log b)^2/log 2)) := mul_le_mul_of_nonneg_left middle Cnn
    _ = _ := by unfold C; ring

set_option maxHeartbeats 500000 in
/-- Bound the sum of the near-slice charges over all possible outside
and exclusive counts in one orientation. -/
theorem nearSeedSlice_sum (R : ER.Edges n) (θ : EdgeField n) (z : Label n b → ℝ)
    (nn : ∀ s, 0 ≤ z s) {zmax η : ℝ} (zbound : ∀ s, z s ≤ zmax) (hη : 0 ≤ η)
    (field : ∀ e ∈ ER.pairs n, |θ e| ≤ η) (s t : Label n b) (hb : 0 < b)
    (small : nearSeedRatio n b ≤ 1/2) :
    (∑ r ∈ (range (b+1)).filter (fun r => 5*r ≤ b), ∑ l ∈ range (b+1),
      ∑ u ∈ (nearSeedSlice s t r l).filter (fun u => retained R u ∧
        (seedRight s t u).card ≤ (seedLeft s t u).card), tiltedThird R θ z s t u) ≤
      4*exp (η*b.choose 2)*zmax*exclusiveBudget b := by
  let C := 2*exp (η*b.choose 2)*zmax
  let B := (range (b+1)).filter (fun r => 5*r ≤ b)
  have znn := (nn s).trans (zbound s)
  have Cnn : 0 ≤ C := by unfold C; positivity
  have hgeom : ∑ r ∈ range (b+1), nearSeedRatio n b^r ≤ 2 := by
    refine (sum_le_sum (g:=fun r => (1/2:ℝ)^r) (fun r _ =>
      pow_le_pow_left₀ (by unfold nearSeedRatio; positivity) small r)).trans ?_
    rw [geom_sum_eq (by norm_num : (1/2:ℝ) ≠ 1)]
    have nn0 : 0 ≤ (1/2:ℝ)^(b+1) := by positivity
    rwa [show (((1/2:ℝ)^(b+1)-1)/((1/2:ℝ)-1)) = 2-2*(1/2:ℝ)^(b+1) by ring,
      sub_le_self_iff, mul_nonneg_iff_of_pos_left (by norm_num)]
  have local_bound (r : ℕ) (hr : r ∈ B) :
      (∑ l ∈ range (b+1), ∑ u ∈ (nearSeedSlice s t r l).filter (fun u => retained R u ∧
        (seedRight s t u).card ≤ (seedLeft s t u).card), tiltedThird R θ z s t u) ≤
      C*exclusiveBudget b*nearSeedRatio n b^r := by
    have a (l : ℕ) : (∑ u ∈ (nearSeedSlice s t r l).filter (fun u => retained R u ∧
        (seedRight s t u).card ≤ (seedLeft s t u).card), tiltedThird R θ z s t u) ≤
        C*nearSeedRatio n b^r*exp ((log b)^2/log 2) :=
      nearSeedSlice_tilted R θ z nn zbound hη field s t hb (mem_filter.mp hr).2
    refine (sum_le_sum (fun l _ => a l)).trans_eq ?_
    simp only [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
    unfold exclusiveBudget
    ring
  refine (sum_le_sum local_bound).trans ?_
  rw [← mul_sum]
  have charge : ∑ r ∈ B, nearSeedRatio n b^r ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun r _ _ => by unfold nearSeedRatio; positivity)).trans hgeom
  exact (mul_le_mul_of_nonneg_left charge (mul_nonneg Cnn (by unfold exclusiveBudget; positivity))).trans_eq
    (by unfold C; ring)

end Response.Zigzag.Replica.FibreRepair

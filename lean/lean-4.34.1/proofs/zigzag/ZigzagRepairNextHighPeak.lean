module

public import ZigzagRepairNextHighPrepared
public import ZigzagProfileUniform
@[expose] public section

/-! Removing at most n^d vertices with d < 1 preserves the peak
exponent, which determines the order of the high-side tilt. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue FibreRepair
variable {n b k : ℕ} {G : Graph n} {q : ℕ × ℕ} {w : ℝ} {f : ℕ → ℕ}

variable {u B X : ℕ → ℕ} {δ d ζ v ε : ℝ}

theorem high_peak (h : Peak u B δ) (hd : d < 1)
    (hx : ∀ᶠ i in atTop, 9499*u i ≤ 10000*X i ∧ X i ≤ u i)
    (hr : ∀ᶠ i in atTop, (u i:ℝ)-(u i:ℝ)^d ≤ X i) :
    Peak X B δ := by
  obtain ⟨x,xt⟩ := part_order h hx
  have half := h.amount.div (OrderAt.fixed h.large (by norm_num : (0:ℝ)<2))
  rw [sub_zero] at half
  refine peak_on_part h x (Root.sandwich_order half h.amount h.large ?_) xt
  have base := OrderAt.base h.large
  have ht := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul
    (((base.power d).add h.small h.large).mul h.small)).smaller base h.large
    (by simp [max_lt_iff,hd])
  have small := ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul h.small).smaller base h.large
    (by norm_num)
  filter_upwards [hx,hr,ht,small,h.large.eventually (eventually_gt_atTop 0)]
    with i hw room bound sm pos
  have hB : 2*B i ≤ u i := by exact_mod_cast sm.le
  have sub : B i ≤ X i := by omega
  have low : (1:ℝ)/2 ≤ ((X i).choose (B i):ℝ)/(u i).choose (B i) := by
    have np : 0 < (u i:ℝ) := by exact_mod_cast pos
    have a := choose_lower pos sub (show B i ≤ u i by omega)
    let q := ((X i-B i:ℕ):ℝ)/(u i)
    have t : -2 ≤ q-1 := by
      have qp : 0 ≤ q := by unfold q; positivity
      linarith
    have b := one_add_mul_le_pow t (B i)
    rw [show 1 + (q-1) = q by ring] at b
    refine le_trans ?_ (b.trans a)
    unfold q
    rw [Nat.cast_sub sub]
    change 2 * (((u i:ℝ)^d + B i)*B i) < u i at bound
    field_simp
    nlinarith only [bound,mul_le_mul_of_nonneg_right room (Nat.cast_nonneg (α:=ℝ) (B i))]
  rw [le_div_iff₀ (by exact_mod_cast Nat.choose_pos (show B i ≤ u i by omega))] at low
  unfold expected
  constructor
  · rw [div_right_comm]
    exact div_le_div_of_nonneg_right (by linarith only [low]) (by positivity)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_mono _ hw.2)) (by positivity)

#print axioms high_peak
end Response.Zigzag.Replica.Profile
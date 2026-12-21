module

public import ZigzagProfileReady
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt Residue
variable {n b k m : ℕ} {G : Graph n} {a w : ℝ}

theorem gap_drift (hn : 0 < n) (hb : 50 ≤ b) (hg : Root.valid b m G)
    (hw : 0 ≤ w) (hs : 2000*(w+1)*(b:ℝ)^2 ≤ n)
    (hk : narrow n b k) (he : k = Residue.upper b m w G)
    (ht : G ∉ Root.errorSet n b m a 0.0005) :
    |fullGap n b k - Root.gapLimit a| ≤ 0.001 := by
  let r := Root.root b m G
  have hp := Root.fits_Icc hn hb hg.1
  have hr : 0 < r := hp.1.pos
  have hl : r+w ≤ (k:ℝ) := by rw [he];exact Nat.le_ceil _
  have hu : (k:ℝ) < r+w+1 := by rw [he];exact Nat.ceil_lt_add_one (by linarith : 0 ≤ r+w)
  have hx : (n:ℝ) ≤ b*r := by
    have ha : (n:ℝ) ≤ (b-2:ℝ)*r := hp.1.high
    linarith
  have hy : (b:ℝ)*(w+1) ≤ 0.0005*k := by
    apply le_of_mul_le_mul_left _ (show 0 < (b:ℝ) by positivity)
    linarith only [hs,hk.1.high,hk.1.pos]
  have h0 : (n:ℝ)/k ≤ n/r := div_le_div_of_nonneg_left (by positivity) hr (by linarith)
  have h1 : (n:ℝ)/r - n/k ≤ 0.0005 := by
    rw [div_sub_div _ _ hr.ne' hk.1.pos.ne',div_le_iff₀ (mul_pos hr hk.1.pos)]
    linarith only [mul_le_mul_of_nonneg_right hx (show 0 ≤ (k:ℝ)-r by linarith),
      mul_le_mul_of_nonneg_left hy hr.le,
      mul_le_mul_of_nonneg_left hu.le (show 0 ≤ (b:ℝ)*r by positivity)]
  simp only [Root.errorSet,mem_filter,mem_univ,true_and,not_le,abs_lt] at ht
  change -0.0005 < (b:ℝ)-n/r-Root.gapLimit a ∧ (b:ℝ)-n/r-Root.gapLimit a < 0.0005 at ht
  unfold fullGap
  rw [abs_le]
  constructor <;> linarith only [ht.1,ht.2,h0,h1]

#print axioms gap_drift
end Response.Zigzag.Replica.Profile

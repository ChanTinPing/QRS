module

public import ZigzagMenuAdjust
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Tilt Residue FibreRepair Profile
variable {n a b x k s : ℕ} {G : Graph n} {q : ℕ × ℕ} {f : ℕ → ℕ}
  {u A B : ℕ → ℕ} {δ d w v ε D : ℝ}

structure Frame (n a b : ℕ) (δ D w : ℝ) : Prop extends Rates n a b D w where
  cost : Costs n a δ w
  gap : ∀ k : ℕ, narrow n a k → |(k:ℝ)-center n a| ≤ D →
    |fullGap n a k - Root.gapLimit δ| ≤ 0.001
  lo : 1/3 ≤ δ
  hi : δ ≤ 1

theorem frames (h : Peak u A δ) (hb : Peak u B (1+δ)) (hd : 1/3 ≤ δ) (hd' : δ ≤ 1)
    (hr : max δ (1-δ) < d) (hd1 : d < 1) (hw : d-δ < w) :
    ∀ᶠ i in atTop, Frame (u i) (A i) (B i) δ ((u i:ℝ)^d) ((u i:ℝ)^w) := by
  filter_upwards [rates h hb hd hd' hr hd1 hw,gap_window h hd hd' hd1,
    costs h (show 0 < w by linarith [(max_lt_iff.mp hr).1])] with i hi hg hc
  exact ⟨hi,{hc with loss := by linarith only [hc.loss,show 0 ≤ (u i:ℝ)^w by positivity]},hg,hd,hd'⟩

theorem Frame.params {b' : ℕ} (h : Frame n a b δ D w) (hk : narrow n a k)
    (hr : |(k:ℝ)-center n a| ≤ D) (hs : (s:ℝ) ≤ D)
    (hu : Profile.Removal n a k s 0 x b') :
    Parameters n a x (removedGap a x b') true := by
  have hg := h.gap k hk hr
  apply hu.upper_params _ _ _ (by have := h.toRates.fits hs;omega) (h.cost.accurate hg)
  · have h1 : 2.88 ≤ 2 / log 2 := (le_div_iff₀ base_pos).mpr (by linarith [log_two_lt_d9])
    unfold Root.gapLimit at hg
    linarith only [h1,h.hi,(abs_le.mp hg).1]
  · have h1 : 2 / log 2 ≤ 2.887 := (div_le_iff₀ base_pos).mpr (by linarith [log_two_gt_d9])
    unfold Root.gapLimit at hg
    linarith only [h1,h.lo,(abs_le.mp hg).2]
  linarith only [(abs_lt.mp h.cost.near).2,mul_le_mul_of_nonneg_right h.lo base_pos.le,log_two_gt_d9]

#print axioms frames
#print axioms Frame.params
end Response.Zigzag.Replica.MenuAnchor

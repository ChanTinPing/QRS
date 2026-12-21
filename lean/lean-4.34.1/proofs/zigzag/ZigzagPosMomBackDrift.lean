module

public import ZigzagPosMomLower
@[expose] public section

/-! Apply the tag shift backwards for the upper truncation.
Only a lower bound on the initial intensity is needed. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate

theorem drift_lower {m J F t Z D K : ℝ} (mn : 0 ≤ m) (tn : 0 ≤ t) (ts : t ≤ 1)
    (qn : 0 ≤ J) (q : J ≤ m*Z) (fn : 0 ≤ F) (dn : 0 ≤ D) (d : F-D ≤ J)
    (err : |exp (-t)-(1+(-t)+(-t)^2/2)| ≤ K*t^3) :
    t^2*m/2-(K*t^3*m+t^2*(m*Z)+t*D) ≤ tagDrift m J F t := by
  have a := drift_bound mn tn ts (le_min qn fn) ((min_le_left J F).trans q)
    (show |min J F - F| ≤ D by
      rw [abs_of_nonpos (sub_nonpos.mpr (min_le_right ..))]
      linarith only [le_min d (sub_le_self F dn)]) err
  apply le_trans (b:=tagDrift m (min J F) F t)
  · linarith only [(abs_le.mp a).1]
  unfold tagDrift
  have z : 0 ≤ 1-exp (-t) := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr tn))
  linarith only [mul_le_mul_of_nonneg_left (min_le_left J F) z]

def scale (x b k : ℕ) := √(topPoissonMean x k b)

theorem scale_order {x b k : ℕ → ℕ} {δ : ℝ}
    (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1) :
    OrderAt x (fun i => scale (x i) (b i) (k i)) ((1-δ)/2) := by
  have a := (topPoissonMean_order h hk).power (1/2)
  rw [show (1/2)*(1-δ) = (1-δ)/2 by ring] at a
  simpa only [scale,Real.sqrt_eq_rpow] using a

theorem tilt_sq {x b k : ℕ} (hk : 0 < k) (hx : b ≤ x) :
    (topTilt x k b)^2*expected x b = topPoissonMean x k b := by
  rw [sq,mul_assoc,topTilt_mul_expected hk hx,topTilt,div_mul_cancel₀ _ (by exact_mod_cast hk.ne')]

theorem tilt_sqrt {x b k : ℕ} (hk : 0 < k) (hx : b ≤ x) :
    topTilt x k b*√(expected x b) = scale x b k := by
  rw [scale,← tilt_sq hk hx,Real.sqrt_mul (sq_nonneg _),sqrt_sq (tilt_nn ..)]

theorem drift_lower_window {x b k : ℕ → ℕ} {δ ε : ℝ} {Z : ℕ → ℝ}
    (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (hz : OrderAt x Z (-δ)) (lo : 1/3 < δ) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ J : ℝ, 0 ≤ J → J ≤ expected (x i) (b i)*Z i →
      (k i:ℝ)-driftCap (x i) ≤ J →
      topPoissonMean (x i) (k i) (b i)/2-ε*scale (x i) (b i) (k i) ≤
        tagDrift (expected (x i) (b i)) J (k i) (topTilt (x i) (k i) (b i)) := by
  obtain ⟨K,kp,rem⟩ := exp_quadratic_error
  have t := topTilt_order h hk
  have tp := t.zero h.large (by linarith)
  have p := ((OrderAt.fixed h.large kp).mul (t.nat 3)).mul h.amount
  have q := (t.nat 2).mul (h.amount.mul hz)
  have r := t.mul (drift_order h)
  have total := ((p.add q h.large).add r h.large).smaller
    ((OrderAt.fixed h.large ep).mul (scale_order h hk)) h.large
    (max_lt (max_lt (by norm_num;linarith) (by norm_num;linarith)) (by linarith))
  have neg : Tendsto (fun i => -topTilt (x i) (k i) (b i)) atTop (𝓝 0) := by simpa using tp.neg
  filter_upwards [t.pos,tp.eventually (gt_mem_nhds zero_lt_one),neg.eventually rem,
    total,h.amount.pos,hk.pos,peak_geometry h] with i pos sm err cost mp kp geom J jn j d
  rw [abs_neg,abs_of_nonneg pos.le] at err
  have e := drift_lower mp.le pos.le sm.le jn j (Nat.cast_nonneg (k i))
    (by unfold driftCap; positivity) d err
  rw [tilt_sq (by exact_mod_cast kp) geom.2.2.1.le] at e
  exact (sub_le_sub le_rfl cost.le).trans e

#print axioms drift_lower_window
end CountGate

end Response.Zigzag.Replica.FibreRepair

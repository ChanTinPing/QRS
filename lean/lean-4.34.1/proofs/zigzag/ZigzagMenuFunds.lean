module

public import ZigzagMenuRealize
@[expose] public section

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Tilt Residue FibreRepair Profile
variable {n a b x k s : ℕ} {G : Graph n} {q : ℕ × ℕ} {f : ℕ → ℕ}
  {u A B : ℕ → ℕ} {δ d w v ε D : ℝ}

variable {z κ : ℝ}

set_option maxHeartbeats 800000 in
theorem single_funds (h : Frame n (b+1) b δ D w) (hk : narrow n (b+1) k)
    (hr : |(k:ℝ)-center n (b+1)| ≤ D) (hs : (s:ℝ) ≤ D) (hw : 1 ≤ w)
    (hq : Dimensions n (b+1) k (s,0))
    (hf : Shape (b+1) (sites n (b+1) (s,0)) (colors k (s,0)) (saddle n (b+1) k (s,0)) f)
    (hj : roomy (b+1) (colors k (s,0))) (hp : 0 < κ)
    (hv : fee z κ * w + 2*κ*scale n (b+1) b ≤ log (baseMass n (b+1) k (s,0)) + w +
      bump n (b+1) b + tilt n (b+1) b * z) :
    0 ≤ logMass (b+1) (sites n (b+1) (s,0)) f ∧
    CountGate.leading (sites n (b+1) (s,0)) b (f b) z (2*κ) ≤
      logMass (b+1) (sites n (b+1) (s,0)) f := by
  have hx := h.toRates.compare hk hr hs hq hf
  have he : tilt n (b+1) b ^ 2 = price n (b+1) b ^ 2 * expected n b := by
    rw [tilt,mul_pow,sq_sqrt h.base.le]
  rw [← he,Nat.add_sub_cancel] at hx
  have ht : 0 ≤ tilt n (b+1) b := mul_nonneg h.price_pos.le (sqrt_nonneg _)
  apply leading_bound (by unfold topPoissonMean; positivity) ht (tilt_le _ _ _) hw hx hp
  have hn : k ≤ n := by
    have ha : (50:ℝ) ≤ (↑(b+1:ℕ):ℝ) := by exact_mod_cast hq.big
    exact_mod_cast (show (k:ℝ) ≤ n by nlinarith only [hk.1.low,hk.1.pos,ha])
  have hk' : 0 < k := by exact_mod_cast hk.1.pos
  have hl := h.cost.penalty hq.big hn (show colors k (s,0) ≤ k by have := hq.fit;omega)
    hq.positive
  have hm := shape_mass hq.big hq.positive hq.nonempty hf (ready hq.big hq.lower hq.upper hj).1
  rw [hq.mass,log_exp] at hv
  have hz := log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hk')
  linarith only [hv,hm,hl,h.toRates.adjusted,hw,hz]

#print axioms single_funds
end Response.Zigzag.Replica.MenuAnchor

module

public import ZigzagRepairNextThermalWindow
public import ZigzagRepairNextThreshold
@[expose] public section

/-! High-side first-moment clipping at S/2 plus a term larger than
√S, uniformly over both the residue and the partition. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness
open Filter
open scoped Topology
variable {x f : ℕ} {V : Block n} {P : Finset (Block n)} {θ β H v : ℝ}


theorem fractional_window {x k b : ℕ → ℕ} {d ζ ε : ℝ} {H : ℕ → ℝ}
    (g : Peak x b d) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (hd : d < 2) (ep : 0 < ε) (hH : OrderAt x H ζ) (hs : 2-d < 2*ζ) :
    ∀ᶠ i in atTop, ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ u^2*topPoissonMean (x i) (k i) (b i) = 1 ∧
      exp (1+3*bandError (b i) - u*H i) ≤ ε := by
  let S i := topPoissonMean (x i) (k i) (b i)
  have hS := poisson_rate g hk
  have root : OrderAt x (fun i => √(S i)) ((1/2)*(2-d)) := by
    simpa only [S,sqrt_eq_rpow] using hS.power (1/2)
  have hR := hH.div root
  have hE := (OrderAt.fixed g.large (show (0:ℝ) < 120 by norm_num)).mul (g.small.nat 2)
  have hW := hE.add (OrderAt.fixed g.large (show 0 < 7 + |log ε| by positivity)) g.large
  filter_upwards [hS.grows g.large (by linarith) |>.eventually (eventually_ge_atTop 1),
    hW.smaller hR g.large (by norm_num; linarith)] with i big a
  have one : 1 ≤ S i := big
  have p : 0 < S i := zero_lt_one.trans_le one
  have r : 1 ≤ √(S i) := by simpa only [sqrt_one] using Real.sqrt_le_sqrt one
  refine ⟨(√(S i))⁻¹,by positivity,inv_le_one_of_one_le₀ r,?_,?_⟩
  · change (√(S i))⁻¹ ^ 2 * S i = 1
    rw [inv_pow,sq_sqrt p.le,inv_mul_cancel₀ p.ne']
  apply (le_log_iff_exp_le ep).mp
  unfold bandError
  rw [←div_eq_inv_mul]
  linarith only [a,neg_le_abs (log ε)]

theorem high_clip_window {n x k b : ℕ → ℕ} {a d p ε ζ : ℝ} {H : ℕ → ℝ}
    (h : Peak n b a) (g : Peak x b d) (hx : OrderAt n (fun i => (x i:ℝ)) 1)
    (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (ht : OrderAt n (fun i => topTilt (x i) (k i) (b i)) p)
    (ha : 6/5 < a) (hd : 3/2 < d) (d2 : d < 2) (pneg : p < 0) (phase : a+p < 6/5)
    (close : a+2*p < 1) (triple : 2*a+3*p < 2) (ep : 0 < ε)
    (hH : OrderAt x H ζ) (hs : 2-d < 2*ζ) :
    ∀ᶠ i in atTop, Replica.Profile.Tests (n i) (x i) (b i) (k i)
      (topPoissonMean (x i) (k i) (b i) / 2 + H i) ε := by
  filter_upwards [fractional_window g hk d2 ep hH hs,
    thermal_window h g hx hk ht ha hd pneg phase close triple,
    cross_sparse_window h g hx hk ht ha hd pneg phase close triple ep]
      with i power approx sparse
  obtain ⟨u,up,ub,pow,small⟩ := power
  refine ⟨?_,sparse⟩
  intro P V f hP
  exact fraction_first hP up ub pow (approx P V f hP 1 zero_le_one (by norm_num))
    (approx P V f hP (1+u) (by linarith) (by linarith)) small

#print axioms high_clip_window
end Witness

end Response.Zigzag.Replica.FibreRepair

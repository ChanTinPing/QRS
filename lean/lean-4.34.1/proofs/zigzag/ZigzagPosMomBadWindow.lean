module

public import ZigzagPosMomBadBound
@[expose] public section

/-! Uniform negligibility of discarded marks for arbitrary
placements throughout the high phase. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate

theorem bad_window {x b k : ℕ → ℕ} {δ ε : ℝ} (h : Peak x b (1+δ))
    (hk : OrderAt x (fun i => (k i:ℝ)) 1) (lo : 1/3 < δ) (hi : δ < 1) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ {P : Finset (Block (x i))}, Shape P (b i) (k i) →
      markMean (singleVertexMarkMass (4*b i)) (badProd P (b i) (k i)) ≤
        ε*(1-topTilt (x i) (k i) (b i))^(k i) := by
  let a := (δ+1/3)/2
  let t (i : ℕ) := (x i:ℝ)^(-a)
  let H (r : ℝ) (p : 0 < r) := OrderAt.fixed h.large p
  have X := OrderAt.base h.large
  have q := topTilt_order h hk
  have ht : OrderAt x t (-a) := by simpa only [t,mul_one] using X.power (-a)
  have s := q.smaller ht h.large (by unfold a;linarith)
  have z := (zcap_order h hk).smaller (H (1/2) (by norm_num)) h.large (by linarith)
  have C := H 2 (by norm_num)
  have D := H 4 (by norm_num)
  have E := ht.mul ((drift_order h).div D)
  have B := (X.mul ((((H 3 (by norm_num)).mul ht).mul (D.mul h.small)).nat 2)).div C
  have F := (C.mul hk).mul (q.nat 2)
  have start := (B.add F h.large).smaller (E.div C) h.large (by
    apply max_lt <;> unfold a <;> norm_num <;> linarith)
  have lim := ((E.div C).grows h.large (by unfold a;linarith)).eventually
    (eventually_ge_atTop (-log (ε/2)))
  filter_upwards [peak_geometry h,hk.pos,ht.pos,s,z,start,lim] with i geom kp tp small zp bound big P p
  have kv : 0 < k i := by exact_mod_cast kp
  have out := badProd_mean (by omega) geom.2.2.1.le kv p zp.le tp small.le
  let β := topTilt (x i) (k i) (b i)
  have bp : 0 ≤ β := tilt_nn ..
  have bs : β ≤ 1/2 := (le_mul_of_one_le_right bp (by linarith [sq_nonneg (b i:ℝ)])).trans zp.le
  have pn : 0 ≤ 1-β := by linarith
  refine out.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg pn _))
  rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply (Real.le_log_iff_exp_le (by positivity : 0 < ε/2)).mp
  change cost (x i) (b i) (t i) +2*k i*β^2 < t i*(driftCap (x i)/4)/2 at bound
  change -log (ε/2) ≤ t i*(driftCap (x i)/4)/2 at big
  linarith only [bound,big]

#print axioms bad_window
end CountGate

end Response.Zigzag.Replica.FibreRepair

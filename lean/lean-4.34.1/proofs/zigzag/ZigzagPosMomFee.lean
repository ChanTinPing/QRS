module

public import ZigzagPosMomExcess
@[expose] public section

/-! All edge, slot and combinatorial overheads are negligible
on the fluctuation scale for the exchange regime. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
variable {x b k : ℕ → ℕ} {δ κ ε : ℝ}

theorem fee_window (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (lo : 1/3 < δ) (hi : δ ≤ 1/2) (kp : 0 < κ) (ep : 0 < ε) :
    ∀ᶠ i in atTop, fee (x i) (b i) (k i) ε+(1+b i)+
        Witness.slotExponent (b i) (Witness.charge (x i)) ≤ κ*scale (x i) (b i) (k i) := by
  let K (r : ℝ) (p : 0 < r) := OrderAt.fixed h.large p
  have X := OrderAt.base h.large
  have D := Witness.charge_rate h.large
  have O := K 1 zero_lt_one
  have T := K 2 (by norm_num)
  have a := (T.mul (h.small.nat 2)).add ((T.mul hk).mul ((topTilt_order h hk).nat 2)) h.large
  have c := (a.add ((eta_order h hk).mul (X.mul h.small)) h.large).add (K ε ep) h.large
  have t := ((T.mul (D.nat 5)).mul (h.small.nat 2)).add ((K 4 (by norm_num)).mul (D.nat 5)) h.large
  have bound := ((c.add (O.add h.small h.large) h.large).add t h.large).smaller
    ((K κ kp).mul (scale_order h hk)) h.large (by
      push_cast
      repeat' first | apply max_lt | linarith)
  exact bound.mono fun _ r => r.le

theorem leading_window (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (lo : 1/3 < δ) (z κ : ℝ) :
    ∀ᶠ i in atTop, leading (x i) (b i) (k i) z κ ≤ (x i:ℝ)^((3:ℝ)/4) := by
  have c := OrderAt.fixed h.large (show 0 < |-z+κ|+1 by positivity)
  have e := ((topPoissonMean_order h hk).add (c.mul (scale_order h hk)) h.large).smaller
    ((OrderAt.base h.large).power (3/4)) h.large (max_lt (by linarith) (by linarith))
  filter_upwards [e,(topPoissonMean_order h hk).pos,(scale_order h hk).pos] with i u sp dp
  unfold leading
  have v := mul_le_mul_of_nonneg_right (show -z+κ ≤ |-z+κ|+1 by linarith [le_abs_self (-z+κ)]) dp.le
  linarith only [u,sp,v]

#print axioms fee_window
end CountGate

end Response.Zigzag.Replica.FibreRepair

module

public import ZigzagProfileWidth
public import ZigzagPlacementWindow
@[expose] public section

/-! Shift the peak and the square-root support condition to the
actual residual cap, one below the observed size. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness
open Filter
open scoped Topology

variable {u B : ℕ → ℕ} {a : ℝ}

theorem pred_peak (h : Peak u B a) : Peak u (fun i => B i-1) (a+1) := by
  refine ⟨h.large,?_,?_⟩
  · have t := h.size.sub ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop (large_log.comp h.large))
    rw [sub_zero] at t
    apply t.congr'
    filter_upwards [h.big.eventually (eventually_ge_atTop (1:ℝ))] with i e
    simp only [Function.comp_apply,Nat.cast_sub (by exact_mod_cast e : 1 ≤ B i),Nat.cast_one,sub_div]
  have size := (((h.amount.mul h.small).mul h.dyadic).div
    ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul h.denominator))
  rw [add_zero,zero_add,show a+2-1 = a+1 by ring] at size
  apply size.cong
  filter_upwards [h.lt,h.big.eventually (eventually_ge_atTop (1:ℝ))] with i hi hb
  rw [pred_count (by exact_mod_cast hb) hi.le,Nat.cast_sub (by omega : B i ≤ u i+1),
    Nat.cast_add,Nat.cast_one]

theorem shifted_slack (h : Peak u B a) :
    Tendsto (fun i => (Replica.Profile.slack (B i):ℝ)/(↑(B i-1):ℝ)) atTop (𝓝 0) := by
  have z := (Replica.Profile.slack_small h).const_mul 2
  rw [mul_zero] at z
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
  · exact Eventually.of_forall fun _ => by positivity
  filter_upwards [h.big.eventually (eventually_ge_atTop (2:ℝ))] with i e
  have b : 2 ≤ B i := by exact_mod_cast e
  have p : 0 < B i-1 := by omega
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    Nat.cast_sub (by omega : 1 ≤ B i),Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left e
    (Nat.cast_nonneg (α:=ℝ) (Replica.Profile.slack (B i)))]

#print axioms pred_peak
#print axioms shifted_slack
end Witness

end Response.Zigzag.Replica.FibreRepair

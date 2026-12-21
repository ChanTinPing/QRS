module

public import ZigzagRepairNextReady
@[expose] public section

/-! Uniform finite preparation from a single peak sequence. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness
open Filter
open scoped Topology

variable {u B : ℕ → ℕ} {a v ζ ε : ℝ}

theorem ready_window (h : Peak u B a) (hv : 1/8 < v) (v1 : v < 1)
    (hz : ζ < v) (he : 0 < ε) :
    ∀ᶠ i in atTop, Ready (u i) (B i) (charge (u i)) ζ v ε := by
  have N := OrderAt.base h.large
  have D := charge_rate h.large
  have M := N.power v
  have F := N.power ζ
  have O := OrderAt.fixed h.large zero_lt_one
  have T := OrderAt.fixed h.large (by norm_num : (0:ℝ) < 2)
  have A := OrderAt.fixed h.large (by norm_num : (0:ℝ) < 32)
  have stress := ((T.mul (D.nat 5)).mul (h.small.nat 2)).add
    ((OrderAt.fixed h.large (by norm_num : (0:ℝ) < 4)).mul (D.nat 5)) h.large
  have total := (F.add (O.add h.small h.large) h.large).add stress h.large
  have main := ((OrderAt.fixed h.large (by norm_num : (0:ℝ) < 32000)).mul h.small).mul
    (O.add h.small h.large)
  have slots := (A.mul h.small).mul (((T.mul (D.nat 5)).mul h.small).add O h.large)
  have gain := (A.mul h.small).mul M
  have m := M.grows h.large (by linarith)
  have d := D.grows h.large (by norm_num)
  filter_upwards [h.large.eventually (eventually_gt_atTop 0),
    h.big.eventually (eventually_ge_atTop (1:ℝ)),N.smaller h.dyadic h.large (by norm_num),
    h.big.eventually (eventually_ge_atTop (200000*log 200000)),
    main.smaller N h.large (by norm_num),slots.smaller N h.large (by norm_num),
    gain.smaller ((OrderAt.fixed h.large (by norm_num : (0:ℝ) < 0.007)).mul N)
      h.large (by norm_num; linarith),
    total.smaller (M.div (OrderAt.fixed h.large (by norm_num : (0:ℝ) < 16)))
      h.large (by norm_num; repeat' first | linarith | constructor),
    m.eventually (eventually_ge_atTop (-16*log (ε/3))),
    d.eventually (eventually_ge_atTop (4/ε)),D.pos]
      with i np bp logN big main' slots' gain' cost little loss dp
  refine ⟨np,by exact_mod_cast bp,?_,?_,main'.le,slots'.le,gain'.le,cost.le,?_,?_⟩
  · have l := log_le_log (by positivity) logN.le
    rw [log_pow] at l
    linarith only [l,bp,mul_le_mul_of_nonneg_left log_two_lt_d9.le
      (Nat.cast_nonneg (α:=ℝ) (B i))]
  · have p : 0 < (B i:ℝ) := zero_lt_one.trans_le bp
    have q := log_le_sub_one_of_pos (show 0 < (B i:ℝ)/200000 by positivity)
    rw [log_div p.ne' (by norm_num)] at q
    linarith only [q,big]
  · have a := exp_le_exp.mpr (show -((u i:ℝ)^v)/16 ≤ log (ε/3) by linarith only [little])
    rw [exp_log (by positivity)] at a
    linarith only [a]
  rw [div_le_iff₀ dp,mul_comm]
  exact (div_le_iff₀ he).mp loss

#print axioms ready_window
end Witness

end Response.Zigzag.Replica.FibreRepair

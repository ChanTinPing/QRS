module

public import ZigzagRepairNextScore
@[expose] public section

/-! Explicit witness parameters in the actual peak window. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness
open Filter
open scoped Topology

def charge (n : ℕ) := (n:ℝ) ^ ((1:ℝ)/40)

theorem charge_pow (n : ℕ) : (n:ℝ) = (charge n)^40 := by
  unfold charge
  rw [← Real.rpow_mul_natCast (by positivity),show (1:ℝ)/40 * ((40:ℕ):ℝ) = 1 by norm_num,
    Real.rpow_one]

theorem charge_rate {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) :
    OrderAt u (fun i => charge (u i)) (1/40) := by
  simpa only [charge,mul_one] using (OrderAt.base hu).power (1/40)

set_option maxRecDepth 4096 in
theorem geometry_window {u b g : ℕ → ℕ} {a : ℝ} (h : Peak u b a) (ha : a < 3)
    (hg : Tendsto (fun i => (g i:ℝ)/b i) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, Geometry (u i) (b i) (g i) (b i/1000) (charge (u i)) := by
  have r := charge_rate h.large
  have m := h.small.add (OrderAt.fixed h.large zero_lt_one) h.large
  filter_upwards [((OrderAt.fixed h.large (by norm_num : (0:ℝ) < 2^10)).smaller r h.large (by norm_num)),
    h.dyadic.smaller (r.nat 82) h.large (by norm_num),
    (r.nat 79).smaller h.dyadic h.large (by norm_num),
    (m.nat 2).smaller r h.large (by norm_num),
    ((OrderAt.fixed h.large (by norm_num : (0:ℝ)<2)).mul h.small).smaller (OrderAt.base h.large)
      h.large (by norm_num), h.big.eventually (eventually_ge_atTop (300000:ℝ)),
    hg.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/200000)),
    h.amount.smaller (r.nat 120) h.large (by norm_num; linarith)]
    with i l dy lo s half big small amount
  have hs : 300000 ≤ b i := by exact_mod_cast big
  have bp : (0:ℝ) < b i := by exact_mod_cast (show 0 < b i by omega)
  have small' : (200000:ℝ) * g i ≤ b i := by linarith only [(div_lt_iff₀ bp).mp small]
  have hn : 200000 * g i ≤ b i := by exact_mod_cast small'
  exact ⟨l.le,charge_pow _,dy.le,lo.le,s.le,by exact_mod_cast half.le,by omega,by omega,
    by omega,amount.le⟩

#print axioms geometry_window
end Witness

end Response.Zigzag.Replica.FibreRepair

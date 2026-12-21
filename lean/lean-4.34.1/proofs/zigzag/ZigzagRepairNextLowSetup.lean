module

public import ZigzagRepairNextSetup
public import ZigzagRepairNextPred
@[expose] public section

/-! Common parameters for all two-size low-side trials. The charging
and width estimates are uniform over the actual residue sizes. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness
open Filter
open scoped Topology

structure LowSetup (n b : ℕ) (ζ v ε : ℝ) : Prop where
  geom : Geometry n (b-1) (Replica.Profile.slack b) ((b-1)/1000) (charge n)
  slot : SlotScale (b-1) ((b-1)/1000) (charge n)
  ready : Ready n (b-1) (charge n) ζ v ε

theorem low_setup {u B : ℕ → ℕ} {a v ζ ε : ℝ}
    (h : Peak u B a) (ha : a ≤ 4/3) (hv : 1/8 < v) (v1 : v < 1)
    (hz : ζ < v) (he : 0 < ε) :
    ∀ᶠ i in atTop, LowSetup (u i) (B i) ζ v ε := by
  have p := pred_peak h
  filter_upwards [geometry_window p (by linarith) (shifted_slack h),
    slot_window p,ready_window p hv v1 hz he] with i g s w
  exact ⟨g,s,w⟩

#print axioms low_setup
end Witness

end Response.Zigzag.Replica.FibreRepair

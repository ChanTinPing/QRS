module

public import ERBandStage
public import Response.ERLower.MarginalMix
@[expose] public section

/-! Fixing just the nominated public macro type does not observe the
hidden tape. In that macro the genuinely distinguished star is drawn
from its physical star-word law, independently of everything else
in the source product. -/
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph Response.ER.Profile Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A : Type} [Fintype A] {d : ℝ} {l k j : ℕ}
    (hd : 0 < d) (stars : Stars l A k)
    (i : Fin j) (z : Z l)

theorem actual_nominal_type_frequency :
    prob (inventory hd stars j) (keep (fun x => (x i).1 = z)) = (tag hd l).w z := by
  unfold prob inventory
  rw [Probe.refresh (Macro.joint hd (tapes stars)) i]
  have one (y : Z l × Tape l A k) :
      avg (iid (Macro.joint hd (tapes stars)) (Fin j))
        (fun a => (keep (fun (x : Input l A k j) => (x i).1 = z)).bit (Function.update a i y)) =
        (if y.1 = z then (1:ℝ) else 0) := by
    simp only [keep,Function.update_self,avg_const]
  simp only [one]
  change avg (SATGraph.joint (tag hd l) (tapes stars)) _ = _
  rw [SATGraph.avg_joint]
  simp [avg,(tapes stars z).total]

set_option maxHeartbeats 280000 in
theorem actual_typed_inventory_refresh (hp : 0 < (tag hd l).w z) (F : Input l A k j → ℝ) :
    avg (after (inventory hd stars j) (keep (fun x => (x i).1 = z))) F =
      avg (tapes stars z) (fun u =>
        avg (inventory hd stars j) (fun x => F (Function.update x i (z,u)))) := by
  have eq := actual_nominal_type_frequency hd stars i z
  apply mul_left_cancel₀ hp.ne'
  rw [← eq,bayes,eq]
  unfold inventory
  rw [Probe.refresh (Macro.joint hd (tapes stars)) i]
  change avg (SATGraph.joint (tag hd l) (tapes stars)) _ = _
  rw [SATGraph.avg_joint]
  unfold avg
  rw [Finset.sum_eq_single z]
  · simp [keep,Function.update_self]
  · intro y _ hy
    simp [keep,Function.update_self,hy]
  · simp

set_option maxHeartbeats 280000 in
/-- Only the nominated star within the nominated macro is resampled.
The temporary old value at its address is overwritten, so no unused
record is smuggled into the shorter old source. -/
theorem actual_typed_inventory_cut_word (hp : 0 < (tag hd l).w z)
    (r : Fin (count z)) (F : Input l A k j → ℝ) :
    avg (after (inventory hd stars j) (keep (fun x => (x i).1 = z))) F =
      avg (stars z) (fun w =>
        avg (iid (stars z) (Fin (count z))) (fun other =>
          avg (inventory hd stars j) (fun x =>
            F (Function.update x i (z,starTape z (Function.update other r w)))))) := by
  rw [actual_typed_inventory_refresh hd stars i z hp]
  rw [tapes,starDraw,SATGraph.avg_push,← Response.ERLower.iid_as_tensor]
  exact Probe.refresh (stars z) r _

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.actual_nominal_type_frequency
#print axioms Response.ERLower.ReportFixed.actual_typed_inventory_refresh
#print axioms Response.ERLower.ReportFixed.actual_typed_inventory_cut_word

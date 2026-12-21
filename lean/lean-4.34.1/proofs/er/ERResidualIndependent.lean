module

public import ERResidualAgreement
public import ERReportWholeOldFreshSplit
public import ERReportActualD2
@[expose] public section

/-! The full old record can be tested jointly with a resampled fresh word. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩
open Response.ER.Pins

open Response.SATGraph.Pairing Response.Observation
variable [Nonempty A] {l k : ℕ} {d : ℝ}


variable {j n : ℕ}
omit [Nonempty A] in
theorem fresh_swap (hd : 0 < d) (π : Stars l A k) (i : Fin j) (z : Z l)
    (s : Fin (count z)) (p : Probe.Law A) (rev : A → A) (a : ℝ)
    (F : (OldSlots (actualStarAddresses i z s) → A) → (Fin n → A) → (Fin j → Z l) →
      (Fin (z.val+1) → A) → ℝ) :
    let R := actualStarAddresses i z s
    let q := after (prefixLaw (after (inventory hd π j) (keep (fun x => (x i).1 = z))) p n)
      (keep (oldBandEvent (rev:=rev) R labels p a))
    avg q (fun x => F (keptWord R (labels x.1)) x.2 (fun y => (x.1 y).1)
      (fun b => labels x.1 (physicalStarPort i z s b))) =
    avg q (fun x => avg (tagWord π z) (F (keptWord R (labels x.1)) x.2 (fun y => (x.1 y).1))) := by
  have hp : 0 < (tag hd l).w z := (actual_public_degree_floor_pos hd l).trans_le
    (actual_public_degree_floor_le hd l z)
  dsimp only
  rw [real_short_old_guard_rebuild hd π i z s p rev a hp,avg_push,avg_push,avg_joint,avg_joint]
  apply congrArg (avg (after (realOldSeedLaw (j:=j) (n:=n) hd π z p)
    (keep (realOldSeedGuard i z s p rev a))))
  funext x
  have kept (w : Star l A k z) :
      keptWord (actualStarAddresses i z s) (labels (replaceTrueStar i z s x.1.1 x.1.2 w)) =
        shortKeptLabel i z s x :=
    replace_true_old_word i z s x.1.1 x.1.2 w (x.1.2 s)
  have fresh (w : Star l A k z) :
      (fun b : Fin (z.val+1) => labels (replaceTrueStar i z s x.1.1 x.1.2 w)
        (physicalStarPort i z s b)) = fun b => (w b).tag := by
    funext b
    exact replace_true_port_read i z s x.1.1 x.1.2 w b
  simp only [rebuildTruePrefix,kept,fresh,fresh_star_keeps_public_macro_labels,avg_const,tagWord,avg_push]

#print axioms fresh_swap
end Response.ERLower.Macro

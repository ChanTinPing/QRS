module

public import Response.SATGraph.Display
public import Response.SATGraph.Costing
public import Response.SATGraph.SideLaw
@[expose] public section

/-!
# Exact factorization of the public observation and its terminal posterior

The graph row is sampled under its true law. Every subsequent probe and
the terminal posterior live in the original row, with no change of the
hidden alphabet in the middle of a scan.
-/

open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

variable {U I : Type} [Fintype U] [Fintype I]

theorem reverse_mix (q : Probe.Law U) (K : U → Probe.Law I) (g : I → U → ℝ) :
    avg (mix q K) (fun i => avg (posterior q K i) (g i)) =
    avg q (fun u => avg (K u) (fun i => g i u)) := by
  rw [avg]
  simp only [posterior_avg]
  simp only [avg,mul_sum]
  rw [sum_comm]

namespace Bipartite.Stage
variable {A Z Y L R J : Type} [Fintype A] [Fintype Z]
    [Fintype Y] [Fintype L] [Fintype R] {m h H t : ℕ}
    (B : Stage A Z Y L R m h H)
    [Fintype J] (test : J → Z → Bool) (μ : Probe.Law J)

abbrev Snap (J : Type) (t : ℕ) := B.Row × Window.Transcript J t

def snapshot (t : ℕ) : Probe.Law (B.Snap J t) :=
  joint (active (push B.prior B.publicRow)) (fun y =>
    mix (inCell B.prior B.publicRow y) (pins μ (B.readings test y) t))

def lastLaw (v : B.Snap J t) :=
  posterior (inCell B.prior B.publicRow v.1) (pins μ (B.readings test v.1) t) v.2

theorem snapshot_raw (t : ℕ) (F : (Y × Graph (L ⊕ R)) → Window.Transcript J t → B.Hidden → ℝ) :
    avg (B.snapshot test μ t) (fun v =>
      avg (B.lastLaw test μ v) (fun w => F v.1.val v.2 w.val)) =
      avg B.prior (fun w => avg (iid μ (Fin t))
        (fun a => F (B.publicRow w) (replies (fun j => test j (B.raw w)) a) w)) := by
  rw [snapshot,avg_joint]
  refine Eq.trans ?_ (label_avg B.prior B.publicRow (fun y w =>
    avg (iid μ (Fin t)) (fun a => F y (replies (fun j => test j (B.raw w)) a) w)))
  apply congrArg (avg _)
  funext y
  rw [show (fun x => avg (B.lastLaw test μ (y,x)) (fun w => F y.val x w.val)) =
    (fun x => avg (posterior (inCell B.prior B.publicRow y) (pins μ (B.readings test y) t) x)
      ((fun x (w : B.Inside y) => F y.val x w.val) x)) from rfl]
  refine (reverse_mix _ _ (fun x (w : B.Inside y) => F y.val x w.val)).trans ?_
  apply congrArg (avg _)
  funext w
  rw [show B.readings test y = fun i => truth (fun u : B.Inside y =>
    test i (B.raw u.val)) from rfl,pins_truth,avg_push]

variable [NeZero H] {ρ θ : ℝ} (v : B.Cover ρ θ)

def panel (s : B.Snap J t) := B.centered s.1 (B.lastLaw test μ s) v

theorem panel_scan (T : ℕ) (F : Reports B.p H → ℝ) :
    (∑ t ∈ range T, avg (B.snapshot test μ t) fun s => F (B.panel test μ v s)) =
      B.exposure v test μ T F := by
  simp only [snapshot,avg_joint,panel,lastLaw]
  rw [← Probe.avg_sum,exposure]
  apply congrArg (avg _)
  funext y
  exact scan_transcripts (inCell B.prior B.publicRow y) μ (B.readings test y)
    (fun u => F (B.centered y u v)) T

end Bipartite.Stage

end Response.SATGraph

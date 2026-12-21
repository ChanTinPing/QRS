module

public import ERBandWindow
public import Response.ERLower.MarginalMix
@[expose] public section

/-! The public output from the iid prefix has the full stage law,
including its ordinary fallback. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

variable {d : ℝ} {k l n : ℕ} {A : Type} [Fintype A]
    (hd : 0 < d) (π : Stars l A k) (rev : A → A) (h : ℕ)

abbrev History (l : ℕ) (A : Type) (k n h : ℕ) :=
  Input l A k n × (Fin (n*B l-h) → A)

def originalPrefix (n : ℕ) := prefixLaw (inventory hd π n) (marginal hd π) (n*B l-h)

def visibleGraph (w : History l A k n h) :=
  push (graphLaw h rev (labels w.1) w.2)
    (fun g => ((fun j => (w.1 j).1),g))

def starStage := sampled (tapes π) (marginal hd π) rev h

theorem prefix_view (n : ℕ) :
    SATGraph.mix (originalPrefix hd π h n) (visibleGraph rev h) =
      observed (tag hd l) (starStage hd π rev h) n := by
  apply law_ext
  intro f
  rw [avg_mix,originalPrefix,prefixLaw,avg_mix,inventory,iid_as_tensor]
  unfold Macro.joint
  rw [conditional_tensor,observed,avg_joint]
  simp only [visibleGraph,avg_push,starStage,sampled,avg_mix,iid_as_tensor]
  rfl

#print axioms prefix_view
end Response.ERLower.Macro

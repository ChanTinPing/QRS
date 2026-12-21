module

public import ERReportJointRootProduct
public import ERResidualBoth
@[expose] public section

/-! Use a single joint comparison in both directions. The return
test can include any continuous weighted socket update. -/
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

structure OutputPair (A : Type) where
  O : Type
  W : Type
  S : Type
  [oFin : Fintype O]
  [wFin : Fintype W]
  [sFin : Fintype S]
  J : Probe.Law (O × W)
  K : Probe.Law (O × W)
  slots : O → Probe.Law S
  word : O → S → W → A
  root : O → S

namespace OutputPair
attribute [local instance] oFin wFin sFin

variable (B : OutputPair A)

def scoreRead (J : Probe.Law (B.O × B.W)) (a : A →₀ ℕ)
    (g f : (Channel A) →ᵇ ℝ) :=
  avg (observeJoint J) (fun o =>
    clippedMonomial a (push (hiddenAfter J o) (B.word o (B.root o))).w *
      g (jointChannel B.slots (hiddenAfter J) B.word o)) -
  avg (observeJoint J) (fun o => f (jointChannel B.slots (hiddenAfter J) B.word o))

def distance := posteriorL1 B.J B.K

def loss (a : A →₀ ℕ) (g f : (Channel A) →ᵇ ℝ) :=
  |B.scoreRead B.J a g f - B.scoreRead B.K a g f|

theorem loss_zero (b : ℕ → OutputPair A) (a : A →₀ ℕ) (g f : (Channel A) →ᵇ ℝ)
    (lim : Tendsto (fun n => (b n).distance) atTop (𝓝 0)) :
    Tendsto (fun n => (b n).loss a g f) atTop (𝓝 0) := by
  have hg (x) : |g.toContinuousMap x| ≤ ‖g‖ := g.norm_coe_le_norm x
  have hf (x) : |f.toContinuousMap x| ≤ ‖f‖ := f.norm_coe_le_norm x
  have old := jointly_actually_rooted_multiplier (fun n => (b n).J) (fun n => (b n).K)
    (fun n => (b n).slots) (fun n => (b n).word) (fun n => (b n).root) a lim
    g.toContinuousMap (norm_nonneg g) hg
  have back := empirical_read_under_actualJointL1 (fun n => (b n).J) (fun n => (b n).K)
    (fun n => (b n).slots) (fun n => (b n).word) lim f.toContinuousMap (norm_nonneg f) hf
  have step := old.add back
  rw [add_zero] at step
  refine squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) step
  unfold loss scoreRead
  rw [sub_sub_sub_comm]
  exact abs_sub _ _

theorem uniform_loss (a : A →₀ ℕ) (g f : (Channel A) →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ b : OutputPair A, b.distance ≤ δ → b.loss a g f < ε := by
  by_contra! fail
  have pos (n : ℕ) : 0 < ((n:ℝ)+1)⁻¹ := by positivity
  choose b small large using fun n => fail _ (pos n)
  have lim : Tendsto (fun n => (b n).distance) atTop (𝓝 0) := by
    refine squeeze_zero (fun i => ?_) small ?_
    · exact sum_nonneg fun _ _ => abs_nonneg _
    · simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0))
  obtain ⟨n,hn⟩ := ((loss_zero b a g f lim).eventually (gt_mem_nhds hε)).exists
  exact (large n).not_gt hn

#print axioms uniform_loss
end OutputPair
end Response.ERLower.Macro

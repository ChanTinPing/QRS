module

public import ERResidualContinuity
@[expose] public section

/-! Sample a physical row, the actual pins and a uniform remaining
hole. These reads use the posterior before recentering. -/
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
variable {Z₀ Y S : Type} [Fintype Z₀] [Fintype Y] [Fintype S] [Nonempty S]
    [Nonempty A] {rev : A → A} {m h H T : ℕ} [NeZero H] [NeZero T]
    {U L : Type} [Fintype U] [Fintype L] (b : SingleStage rev Z₀ Y S m h H)
    (u : Probe.Law U) (star : U → Fin h → A) (layout : L × Bool ≃ Fin h)

abbrev obs (T : ℕ) := Σ _y : b.Row, ActualPins T S A

def obsLaw (T : ℕ) [NeZero T] : Probe.Law (obs b T) :=
  stacked b.rowLaw fun y => pinHistory (b.physical_window y u star layout) T

def pinned (o : obs b T) : Probe.Law (b.Inside o.1) :=
  let M := b.physical_window o.1 u star layout
  Response.SATGraph.posterior M.base (pins (uniform (S × A)) M.window.query o.2.1.val) o.2.2

def addrLaw (o : obs b T) (i : Fin H) : Probe.Law A :=
  push (pinned b u star layout o) (fun w => b.tags w.val (b.holeNumbering o.1 i).val)

def channelAt (o : obs b T) : Channel A :=
  uncentered (b.physical_window o.1 u star layout) (pinned b u star layout o)

def rawAverage (T : ℕ) [NeZero T] (f : Channel A → ℝ) :=
  avg (obsLaw b u star layout T) (fun o => f (channelAt b u star layout o))

omit [NeZero T] in
theorem channel_moment (j : A →₀ ℕ) (o : obs b T) :
    momentRead j (channelAt b u star layout o) = avg (uniform (Fin H))
      (fun i => clippedMonomial j (addrLaw b u star layout o i).w) := by
  rw [channelAt,uncentered_moment]
  rfl

omit [NeZero T] in
theorem stage_recenter (p : Probe.Law A) {p₀ ε : ℝ} (h₀ : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ p.w a)
    (i : ℕ) (near : b.NearStock p (tolerance i)) (T : ℕ) [NeZero T]
    (f : C(Channel A, ℝ))
    (step : ∀ Γ Δ : Channel A, (∀ j, |momentRead j Γ - momentRead j Δ| ≤
      testSize j * Fintype.card A * (tolerance i / (tolerance i + p₀))) → |f Γ - f Δ| < ε) :
    |(∫ Γ, f Γ ∂(stageReportLaw b p u star layout near (tol_pos i) h₀ hp₀ T).val) -
      rawAverage b u star layout T f| ≤ ε := by
  rw [stageReportLaw,atoms_read,rawAverage]
  refine (abs_avg_sub _ _ _).trans ?_
  apply le_trans _ (avg_const (obsLaw b u star layout T) ε).le
  apply Probe.mono
  intro o
  apply le_of_lt
  apply step
  intro j
  rw [channelAt,uncentered_moment]
  exact empiricalRootRead_moment_error _ _ _ _ _ _ _ _

#print axioms stage_recenter
end Response.ERLower.Macro

module

public import ERResidualPalm
@[expose] public section

/-! Convert the return read to a sum with the random public group
frequencies on the very same hidden realization as the price. -/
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
    [Nonempty A] {rev : A → A} {m h H : ℕ} [NeZero H]
    (b : SingleStage rev Z₀ Y S m h H) (T : ℕ) [NeZero T]
    {D : Type} [Fintype D] (tag : S → Y → D)
variable (f : D → PhysicalRecord T Y S A → Probe.Law Z₀ → ℝ)

omit [Fintype D] [NeZero H] in
theorem record_bound {R : ℝ} (hf : ∀ d o q, |f d o q| ≤ R) (d : D) (x : b.Hidden) :
    |recordTest b T f d x| ≤ R := by
  unfold recordTest
  exact (Reverse.avg_abs _ (fun _ => hf d _ _)).trans_eq (avg_const _ R)

variable {U L : Type} [Fintype U] [Fintype L]
    (u : Probe.Law U) (star : U → Fin h → A) (layout : L × Bool ≃ Fin h)

include u star layout in
theorem return_weights :
    nominated b T tag (fun _ d => f d) =
      ∑ d, avg b.original (fun x => groupRate b tag x d * recordTest b T f d x) := by
  rw [nominated_exact b u star layout,physical_hidden,← Response.SATGraph.avg_sum]
  apply congrArg (avg b.original)
  funext x
  unfold recordTest
  simp_rw [← Probe.scale]
  rw [← Response.SATGraph.avg_sum]
  apply congrArg (avg (actualStagePins b T (b.raw x)))
  funext a
  exact graph_group b T tag x a (fun d =>
    f d (actualRecord b T x a) (hiddenAfter (physicalJoint b T b.original) (actualRecord b T x a)))

omit [NeZero H] in
theorem fixed_weights (σ : D → ℝ) :
    physicalRead b T b.original (fun o q => ∑ d, σ d * f d o q) =
      ∑ d, avg b.original (fun x => σ d * recordTest b T f d x) := by
  rw [physical_hidden,← Response.SATGraph.avg_sum]
  apply congrArg (avg b.original)
  funext x
  unfold recordTest
  simp_rw [← Probe.scale]
  rw [← Response.SATGraph.avg_sum]

#print axioms return_weights
#print axioms fixed_weights
end Response.ERLower.Macro

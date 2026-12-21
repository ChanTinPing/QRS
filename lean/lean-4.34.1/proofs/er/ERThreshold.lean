module

public import ERResidualEqual
public import ERResidualPhysical
public import ERResidualFinalPhysical
@[expose] public section

/-! Large-colour threshold and chromatic-number location for the Erdős–Rényi graph. -/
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

open Response.SATGraph.Pairing
variable [Nonempty A] {l k : ℕ} {d : ℝ}


theorem physical_limit (hd : 0 < d) (π : Stars l A k) (rev : A → A)
    (p : ∀ a, 0 < supply hd π a) : PhysicalComparison hd π rev := by
  obtain ⟨a,_,ha⟩ := exists_min_image univ (supply hd π) univ_nonempty
  exact physical_comparison hd π rev (p a) (fun b => ha b (mem_univ b)) (guard_agrees hd π rev)

end Response.ERLower.Macro

namespace Response.ERLower.WordKernel
open Filter Response.ER Macro

theorem er_threshold_location :
    largeColourThreshold ∧ (∀ᶠ k : ℕ in atTop, fixedSides k) ∧
      (∀ᶠ d : ℝ in atTop, ∃ k, location d k) := by
  apply consequences_of_physical
  refine Eventually.of_forall fun k d w _ D => Eventually.of_forall fun l => ?_
  let _ := physical_inhabited w.pos (population w.pos w.hk D l)
  exact physical_limit w.pos _ _ (Stock.positive w.pos _)

#print axioms er_threshold_location
end Response.ERLower.WordKernel

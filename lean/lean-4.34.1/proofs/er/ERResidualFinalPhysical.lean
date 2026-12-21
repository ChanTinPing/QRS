module

public import ERResidualPositions
@[expose] public section

/-! The physical letter experiment is the remaining input for the threshold and location results. -/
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


theorem physical_to_pairs {hd : 0 < d} {π : Stars l A k} {rev : A → A}
    (p : ∀ a, 0 < supply hd π a) (h : PhysicalComparison hd π rev) :
    ComparePairs hd π rev := by
  obtain ⟨a,_,ha⟩ := exists_min_image univ (supply hd π) univ_nonempty
  exact pairs_of_positions (p a) (fun b => ha b (mem_univ b))
    (positions_of_physical (p a) (fun b => ha b (mem_univ b)) h)

omit [Nonempty A] in
theorem physical_inhabited (hd : 0 < d) (π : Stars l A k) : Nonempty A := by
  by_contra h
  have h' : (univ : Finset A) = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr (fun a _ => h ⟨a⟩)
  have e := (marginal hd π).total
  rw [h',sum_empty] at e
  exact zero_ne_one e

end Response.ERLower.Macro

namespace Response.ERLower.WordKernel
open Filter Response.ER Macro

theorem consequences_of_physical
    (cmp : ∀ᶠ k : ℕ in atTop, ∀ (d : ℝ) (w : Mixed.Scale k d), 0 < score k d →
      ∀ D, ∀ᶠ l in atTop,
        letI := physical_inhabited w.pos (population w.pos w.hk D l)
        PhysicalComparison w.pos (population w.pos w.hk D l) (reversal w.pos w.hk D l)) :
    largeColourThreshold ∧ (∀ᶠ k : ℕ in atTop,fixedSides k) ∧
      (∀ᶠ d : ℝ in atTop, ∃ k,location d k) := by
  apply consequences_of_pairs
  filter_upwards [cmp] with k h
  intro d w hs D
  filter_upwards [h d w hs D] with l p
  let _ := physical_inhabited w.pos (population w.pos w.hk D l)
  exact physical_to_pairs (Stock.positive w.pos _) p

#print axioms consequences_of_physical
end Response.ERLower.WordKernel

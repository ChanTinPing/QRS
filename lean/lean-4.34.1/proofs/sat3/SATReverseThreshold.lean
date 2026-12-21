module

public import SATReverseRealization
@[expose] public section

/-!
# From the stationary bill to ordinary random 3-SAT

All the graph and repair inputs are discharged by the same finite factories
in `realization_actual`.  The only analytic sign hypothesis remaining in this
module is `StationaryBill 0`; a separate module supplies its certificate.
In `properSat u` each clause has three distinct variable names.  The switch
`u = true` additionally forbids duplicate signed clauses up to permutation.
The auxiliary `fixedSat` model samples all literal slots with replacement.
No limit of the probability at the critical density is asserted.
-/
noncomputable section
namespace Response.SATModel.Boundary
open Filter Topology

theorem energy_of_stationary_bill (hs : StationaryBill 0) :
    Tendsto (fun n => energy n density) atTop (𝓝 0) :=
  SATGraph.PaperFactory.Available.zero density_pos
    (by simpa using available le_rfl hs ReverseReport.Cavity.realization_actual)

theorem threshold_of_stationary_bill (hs : StationaryBill 0)
    {a : ℝ} {m : ℕ → ℕ} (ha : 0 ≤ a)
    (hm : Tendsto (fun n => (m n : ℝ)/n) atTop (𝓝 a)) :
    (a < density → Tendsto (fun n => fixedSat n (m n)) atTop (𝓝 1) ∧
      ∀ u, Tendsto (fun n => properSat u n (m n)) atTop (𝓝 1)) ∧
    (density < a → Tendsto (fun n => fixedSat n (m n)) atTop (𝓝 0) ∧
      ∀ u, Tendsto (fun n => properSat u n (m n)) atTop (𝓝 0)) :=
  strict_sides chosen density_lt (energy_of_stationary_bill hs) ha hm

theorem proper_floor_of_stationary_bill (hs : StationaryBill 0)
    {a : ℝ} (ha : 0 ≤ a) (u : Bool) :
    (a < density → Tendsto (fun n => properSat u n ⌊a*n⌋₊) atTop (𝓝 1)) ∧
    (density < a → Tendsto (fun n => properSat u n ⌊a*n⌋₊) atTop (𝓝 0)) := by
  have h := threshold_of_stationary_bill hs ha (floor_density ha)
  exact ⟨fun hl => (h.1 hl).2 u, fun hu => (h.2 hu).2 u⟩

#print axioms energy_of_stationary_bill
#print axioms threshold_of_stationary_bill
#print axioms proper_floor_of_stationary_bill
end Response.SATModel.Boundary

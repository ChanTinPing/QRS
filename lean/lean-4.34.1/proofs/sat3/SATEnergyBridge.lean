module

public import Response.SATModel.Release
@[expose] public section

/-!
# A finite repair diagonal suffices for the verified ordinary-model sides

No selected-channel estimate or production of a planted graph law is asserted here.
The input is a law on the actual ordered formula, with a finite repair and an
observable (not hidden-label) entropy bill. The graph-portfolio entry below uses
the already verified redraw map.
-/

noncomputable section
namespace Response.SATModel.EnergyBridge

open Filter Set Response.ER
open scoped Topology
open Response.SATGraph

/-- Repairs may depend on the entire realized ordered formula. -/
structure RepairDiagonal (b : ℝ) where
  N : ℕ → ℕ
  M : ℕ → ℕ
  law : ∀ i, Probe.Law (Formula (N i) (M i))
  repair : ∀ i, Formula (N i) (M i) → Assignment (N i)
  growing : Tendsto N atTop atTop
  density : Tendsto (fun i => (M i : ℝ) / N i) atTop (𝓝 b)
  defects : Tendsto (fun i =>
    Probe.avg (law i) (fun F => (violations F (repair i F) : ℝ)) / N i) atTop (𝓝 0)
  paid : Tendsto (fun i => flatCost (law i) / N i) atTop (𝓝 0)

theorem RepairDiagonal.planting {b : ℝ} (W : RepairDiagonal b) : Nonempty (Planting b 0) := by
  refine ⟨⟨W.N, W.M, W.law, _, W.growing, W.density, ?_, ?_, W.paid⟩⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds W.defects
    · exact Eventually.of_forall fun i =>
        div_nonneg (Probe.nonneg _ fun _ => Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact Eventually.of_forall fun i =>
        div_le_div_of_nonneg_right (Probe.mono _ fun F => by
          exact_mod_cast opt_le F (W.repair i F)) (Nat.cast_nonneg _)
  · exact Eventually.of_forall fun _ => le_rfl

theorem RepairDiagonal.zero_energy {b : ℝ} (hb : 0 ≤ b) (W : RepairDiagonal b) :
    Tendsto (fun n => energy n b) atTop (𝓝 0) := by
  obtain ⟨P⟩ := W.planting
  exact P.zero_energy hb

/-- The verified choice of root/prior makes one genuine zero-cost witness suffice. -/
theorem hz_of_repair (W : RepairDiagonal Boundary.density) :
    ∀ b ∈ Ioo Field.lower Field.upper, ∀ P ∈ Field.Box,
      ZeroAt b P → Tendsto (fun n => energy n b) atTop (𝓝 0) := by
  intro b hb P hp hz
  obtain ⟨rfl, _⟩ := Boundary.unique hb hp hz
  exact W.zero_energy Boundary.density_pos.le

theorem hz_of_portfolio {Z : ℕ → Type} [∀ i, Fintype (Z i)]
    (W : Portfolio Boundary.density 0 Z) :
    ∀ b ∈ Ioo Field.lower Field.upper, ∀ P ∈ Field.Box,
      ZeroAt b P → Tendsto (fun n => energy n b) atTop (𝓝 0) := by
  intro b hb P hp hz
  obtain ⟨rfl, _⟩ := Boundary.unique hb hp hz
  exact (W.decode Boundary.density_pos).zero_energy Boundary.density_pos.le

/-- Conclusion of the verified side theorem, without a hypothesis on energy. -/
abbrev ModelSides : Prop :=
  ∃ b ∈ Ioo Field.lower Field.upper, ∃ P ∈ Field.Box, ZeroAt b P ∧
    ∀ a : ℝ, 0 ≤ a → ∀ m : ℕ → ℕ, Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 a) →
      (a < b → Tendsto (fun n => fixedSat n (m n)) atTop (𝓝 1) ∧
        ∀ u, Tendsto (fun n => properSat u n (m n)) atTop (𝓝 1)) ∧
      (b < a → Tendsto (fun n => fixedSat n (m n)) atTop (𝓝 0) ∧
        ∀ u, Tendsto (fun n => properSat u n (m n)) atTop (𝓝 0))

theorem verified_sides_of_repair (W : RepairDiagonal Boundary.density) : ModelSides :=
  Field.verified_sides (hz_of_repair W)

theorem verified_sides_of_portfolio {Z : ℕ → Type} [∀ i, Fintype (Z i)]
    (W : Portfolio Boundary.density 0 Z) : ModelSides :=
  Field.verified_sides (hz_of_portfolio W)

#print axioms RepairDiagonal.planting
#print axioms RepairDiagonal.zero_energy
#print axioms hz_of_repair
#print axioms hz_of_portfolio
#print axioms verified_sides_of_repair
#print axioms verified_sides_of_portfolio
end Response.SATModel.EnergyBridge

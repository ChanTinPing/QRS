module

public import ERResidualProjection
public import ERReportActualD2
@[expose] public section

/-! Pin edit budget on the actual nominal star, followed by joint projection. -/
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


variable {Z₀ Y S : Type} [Fintype Z₀] [Fintype Y] [Fintype S] [Nonempty S]
    {m h H t : ℕ} {rev : A → A}
    (b : SingleStage rev Z₀ Y S (m+t) h H)
    (T : ℕ) [NeZero T] (R : Finset S) (r : S) (hr : r ∈ R)
    (e : Fin t ≃ SiblingSlots R r)

include hr e in
theorem pin_edit [Nonempty (OldSlots R)] (z : Z₀) (P : Pairing rev (b.words z)) :
    posteriorL1 (actualPinnedStageEmission b T z P) (oldPinnedStageEmission b R T z P) ≤
      2*(T:ℝ)*((t+1:ℕ):ℝ)/Fintype.card S := by
  have hc := old_physical_card R r hr e
  have hm : Fintype.card (OldSlots R) = Fintype.card S - R.card := by
    rw [Fintype.card_subtype_compl]
    simp
  have he : R.card = t+1 := by have := card_le_univ R; omega
  simpa only [he] using actual_old_pin_emission b R T z P

include hr e b in
omit [Fintype Y] [Nonempty S] [Nonempty A] [NeZero T] in
theorem physical_old_nonempty (p : 0 < H) (n : 0 < m) : Nonempty (OldSlots R) := by
  have hc := old_physical_card R r hr e
  have hs := b.size
  apply Fintype.card_pos_iff.mp
  omega

#print axioms pin_edit
end Response.ERLower.Macro

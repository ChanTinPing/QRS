module

public import ERReportHistory
@[expose] public section

/-! The representation of the patch packet is independent of the
choice of decidable equality on edge indices. -/
noncomputable section
namespace Response.ERLower.ReportFixed
open Filter Finset Response.ER Response.ER.Probe Response.SATGraph
open scoped Classical Topology

open MeasureTheory
variable {A Z Y S L U : Type} [Fintype A] [Fintype Z] [Fintype Y]
  [Fintype S] [Fintype L] [Fintype U] [Nonempty S] [Nonempty A]
  {rev : A → A} {m h H : ℕ} [NeZero H]
  (b : SingleStage rev Z Y S m h H) (p : Probe.Law A)
  (u : Probe.Law U) (star : U → Fin h → A) (layout : L × Bool ≃ Fin h)
  {ρ p₀ : ℝ} (near : b.NearStock p ρ)
  (hρ : 0 ≤ ρ) (h₀ : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ p.w a)

local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩

theorem actual_at (y : b.Row) {T : ℕ} (o : ActualPins T S A) :
    ∃ C : Centered (uniform (Fin H)) p, reportedOn (b.physical_window y u star layout) p
      (b.window_near p u star layout near y) hρ h₀ hp₀ o = centeredChannel C := by
  unfold reportedOn physicalChannel
  exact ⟨_,rfl⟩

theorem calibrated_read_dec [dec : DecidableEq L] (T : ℕ) [NeZero T] :
    (T : ℝ)⁻¹ * b.calibratedPrice p u star layout near hρ h₀ hp₀ T =
      ∫ Γ, packetPrice (⟨u, fun w => rev ∘ star w⟩ : Packet A U h) p.w Γ -
        packetPrice (⟨iid b.requests L, fun v => rev ∘ Pairing.asks rev v ∘ layout.symm⟩ :
          Packet A (L → A) h) p.w Γ
        ∂(stageReportLaw b p u star layout near hρ h₀ hp₀ T).val := by
  have eq : dec = Classical.typeDecidableEq L := Subsingleton.elim _ _
  subst dec
  exact calibratedPrice_div_eq_stageReportLaw b p u star layout near hρ h₀ hp₀ T

end Response.ERLower.ReportFixed

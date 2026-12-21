module

public import ERReportPrice
public import Response.ERLower.SingleCertified
@[expose] public section

/-! Bind both actual add/repair packets to the same calibrated report law
in the existing physical SingleStage window. -/
open MeasureTheory
open Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph
open scoped Classical
noncomputable section
namespace Response.ERLower.ReportFixed

section Window
variable {A I S L W U V : Type} {rev : A → A} {h : ℕ}
  [Fintype A] [Fintype I] [Fintype S] [Fintype L] [Fintype W] [Fintype U] [Fintype V]
  [Nonempty A] [Nonempty I] [Nonempty S]
  (M : SingleWindowData rev I S L W U V h) (p : Probe.Law A)
  {ρ p₀ : ℝ} (near : M.RelativeStock p ρ)
  (hρ : 0 ≤ ρ) (h₀ : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ p.w a)

def physicalChannel (q : Probe.Law W) : Channel A :=
  centeredChannel (M.centered p near hρ h₀ hp₀ q)

theorem physicalChannel_calibrated (q : Probe.Law W) :
    Calibrated (physicalChannel M p near hρ h₀ hp₀ q) p :=
  centeredChannel_calibrated _

def physicalTrial (T : ℕ) : ℝ :=
  scan (uniform (S × A)) M.window.query
    (fun q => packetPrice M.window.add.packet p.w (physicalChannel M p near hρ h₀ hp₀ q) -
      packetPrice M.window.repair.packet p.w (physicalChannel M p near hρ h₀ hp₀ q)) T M.base

theorem physicalTrial_eq_centered (T : ℕ) :
    physicalTrial M p near hρ h₀ hp₀ T = M.centeredTrial p near hρ h₀ hp₀ T := by
  unfold physicalTrial SingleWindowData.centeredTrial physicalChannel
  simp only [packetPrice_centered]
  rfl

end Window

section Stage
variable {A Z Y S L U : Type} [Fintype A] [Fintype Z] [Fintype Y]
  [Fintype S] [Fintype L] [Fintype U] [Nonempty S] [Nonempty A]
  {rev : A → A} {m h H : ℕ} [NeZero H]
  (B : SingleStage rev Z Y S m h H) (p : Probe.Law A)
  (u : Probe.Law U) (star : U → Fin h → A) (layout : L × Bool ≃ Fin h)
  {ρ p₀ : ℝ} (near : B.NearStock p ρ)
  (hρ : 0 ≤ ρ) (h₀ : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ p.w a)

/-- The two exact finite packet prices are read on the identical random
physical row and pin profile, before any limit or replacement. -/
theorem calibratedPrice_actual_reports (T : ℕ) :
    B.calibratedPrice p u star layout near hρ h₀ hp₀ T =
      avg B.rowLaw (fun y => physicalTrial (B.physical_window y u star layout) p
        (B.window_near p u star layout near y) hρ h₀ hp₀ T) := by
  simp only [SingleStage.calibratedPrice, physicalTrial_eq_centered]

end Stage
end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.calibratedPrice_actual_reports

module

public import ERReportWindow
public import Response.SATGraph.Transcript
@[expose] public section

/-! The one empirical report distribution appearing in both the pinned
entropy price and the nominated-hole comparison. It samples a visible
row, then a uniform pin depth, then the actual pin transcript. -/

open scoped BigOperators Classical
open MeasureTheory Finset
open Response.ER Response.ER.Probe Response.SATGraph
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩

section Window
variable {I S L W U V : Type} {rev : A → A} {h T : ℕ}
  [Fintype I] [Fintype S] [Fintype L] [Fintype W] [Fintype U] [Fintype V]
  [Nonempty A] [Nonempty I] [Nonempty S] [NeZero T]
  (M : SingleWindowData rev I S L W U V h) (p : Probe.Law A)
  {ρ p₀ : ℝ} (near : M.RelativeStock p ρ)
  (hρ : 0 ≤ ρ) (h₀ : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ p.w a)

abbrev ActualPins (T : ℕ) (S A : Type) := Σ t : Fin T, Fin t.val → (S × A) × Bool

def pinHistory (T : ℕ) [NeZero T] : Probe.Law (ActualPins T S A) :=
  stacked (uniform (Fin T)) (fun t => mix M.base (pins (uniform (S × A)) M.window.query t.val))

def reportedOn (o : ActualPins T S A) : Channel A :=
  physicalChannel M p near hρ h₀ hp₀
    (Response.SATGraph.posterior M.base (pins (uniform (S × A)) M.window.query o.1.val) o.2)

def windowReportLaw (T : ℕ) [NeZero T] : ProbabilityMeasure (Channel A) :=
  ⟨atoms (pinHistory M T) (reportedOn M p near hρ h₀ hp₀), atoms_probability _ _⟩

omit [NeZero T] in
theorem windowReportLaw_read (T : ℕ) [NeZero T] (f : Channel A → ℝ) :
    ∫ Γ, f Γ ∂(windowReportLaw M p near hρ h₀ hp₀ T).val =
      (T : ℝ)⁻¹ * scan (uniform (S × A)) M.window.query
        (fun q => f (physicalChannel M p near hρ h₀ hp₀ q)) T M.base := by
  change (∫ Γ, f Γ ∂atoms (pinHistory M T) (reportedOn M p near hρ h₀ hp₀)) = _
  rw [atoms_read, pinHistory, avg_stacked]
  change avg (uniform (Fin T)) (fun t =>
    informed M.base (pins (uniform (S × A)) M.window.query t.val)
      (fun q => f (physicalChannel M p near hρ h₀ hp₀ q))) = _
  rw [← scan_transcripts]
  simp only [avg, uniform, Fintype.card_fin, ← mul_sum]
  exact congrArg (fun u => (T : ℝ)⁻¹ * u) (Fin.sum_univ_eq_sum_range (fun t : ℕ =>
    informed M.base (pins (uniform (S × A)) M.window.query t)
      (fun q => f (physicalChannel M p near hρ h₀ hp₀ q))) T)

end Window

section Stage
variable {Z Y S L U : Type} [Fintype Z] [Fintype Y]
  [Fintype S] [Fintype L] [Fintype U] [Nonempty S] [Nonempty A]
  {rev : A → A} {m h H : ℕ} [NeZero H]
  (B : SingleStage rev Z Y S m h H) (p : Probe.Law A)
  (u : Probe.Law U) (star : U → Fin h → A) (layout : L × Bool ≃ Fin h)
  {ρ p₀ : ℝ} (near : B.NearStock p ρ)
  (hρ : 0 ≤ ρ) (h₀ : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ p.w a)

def stageReportLaw (T : ℕ) [NeZero T] : ProbabilityMeasure (Channel A) :=
  let P := stacked B.rowLaw (fun y => pinHistory (B.physical_window y u star layout) T)
  let F := fun o : Σ _y : B.Row, ActualPins T S A =>
    reportedOn (B.physical_window o.1 u star layout) p
      (B.window_near p u star layout near o.1) hρ h₀ hp₀ o.2
  ⟨atoms P F, atoms_probability _ _⟩

theorem stageReportLaw_read (T : ℕ) [NeZero T] (f : Channel A → ℝ) :
    ∫ Γ, f Γ ∂(stageReportLaw B p u star layout near hρ h₀ hp₀ T).val =
      (T : ℝ)⁻¹ * avg B.rowLaw (fun y =>
        let M := B.physical_window y u star layout
        scan (uniform (S × A)) M.window.query
          (fun q => f (physicalChannel M p (B.window_near p u star layout near y) hρ h₀ hp₀ q))
          T M.base) := by
  unfold stageReportLaw
  rw [atoms_read, avg_stacked, ← Probe.scale]
  apply congrArg (avg B.rowLaw)
  funext y
  have K := windowReportLaw_read (B.physical_window y u star layout) p
    (B.window_near p u star layout near y) hρ h₀ hp₀ T f
  change (∫ Γ, f Γ ∂atoms (pinHistory (B.physical_window y u star layout) T)
    (reportedOn (B.physical_window y u star layout) p
      (B.window_near p u star layout near y) hρ h₀ hp₀)) = _ at K
  rw [atoms_read] at K
  exact K

/-- The literal price per pin depth is a single weak-law integral against
the actual empirical distribution, not just separate row formulas. -/
theorem calibratedPrice_div_eq_stageReportLaw (T : ℕ) [NeZero T] :
    (T : ℝ)⁻¹ * B.calibratedPrice p u star layout near hρ h₀ hp₀ T =
      ∫ Γ, packetPrice (⟨u, fun w => rev ∘ star w⟩ : Packet A U h) p.w Γ -
        packetPrice (⟨iid B.requests L, fun v => rev ∘ Pairing.asks rev v ∘ layout.symm⟩ :
          Packet A (L → A) h) p.w Γ
        ∂(stageReportLaw B p u star layout near hρ h₀ hp₀ T).val := by
  rw [stageReportLaw_read, calibratedPrice_actual_reports]
  rfl

end Stage
end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.stageReportLaw_read
#print axioms Response.ERLower.ReportFixed.calibratedPrice_div_eq_stageReportLaw

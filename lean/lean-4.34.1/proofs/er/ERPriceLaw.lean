module

public import ERPriceScore
public import ERPriceIndex
@[expose] public section

/-! A common empirical channel for every value of the independent
public degree. The report measure is taken before adding new data. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool
open scoped Classical Topology

open ReportFixed MeasureTheory

variable {A : Type} [Fintype A] [Nonempty A] {k l : ℕ} (π : Stars l A k)
    {Z₀ Y S : Type} [Fintype Z₀] [Fintype Y] [Fintype S] [Nonempty S]
    {rev : A → A} {m H : ℕ} [NeZero H]
    (b : SingleStage rev Z₀ Y S m (2*B l) H) (p : Probe.Law A)
    {ρ p₀ : ℝ} (near : b.NearStock p ρ)
    (hρ : 0 ≤ ρ) (h₀ : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ p.w a)
    (T : ℕ) [NeZero T]

local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩

def empirical :=
  stageReportLaw b p (tapes π 0) starTags (portLayout l) near hρ h₀ hp₀ T

theorem single_price (hp : b.requests = p) (j : Z l) :
    (T:ℝ)⁻¹ * b.calibratedPrice p (tapes π j) starTags (portLayout l) near hρ h₀ hp₀ T =
      B l * ∫ Γ, degreePrice π rev p j Γ ∂(empirical π b p near hρ h₀ hp₀ T).val := by
  rw [calibrated_read_dec]
  unfold empirical stageReportLaw
  rw [atoms_read,atoms_read,← Probe.scale]
  apply congrArg (avg _)
  funext o
  have pos (a) := h₀.trans_le (hp₀ a)
  simp only [hp]
  obtain ⟨C,e⟩ := actual_at b p (tapes π j) starTags (portLayout l) near hρ h₀ hp₀ o.1 o.2
  erw [e]
  exact price_at_center π rev C pos j

theorem public_integral (hp : b.requests = p) (q : Probe.Law (Z l)) :
    (T:ℝ)⁻¹ * b.publicBill starTags (portLayout l) q (tapes π) p near hρ h₀ hp₀ T =
      B l * ∫ Γ, reportScore π rev q p Γ ∂(empirical π b p near hρ h₀ hp₀ T).val := by
  rw [SingleStage.publicBill,← Probe.scale]
  simp_rw [single_price π b p near hρ h₀ hp₀ T hp]
  rw [Probe.scale]
  unfold empirical stageReportLaw
  simp only [atoms_read,reportScore]
  rw [Probe.swap q]

#print axioms public_integral
end Response.ERLower.Macro

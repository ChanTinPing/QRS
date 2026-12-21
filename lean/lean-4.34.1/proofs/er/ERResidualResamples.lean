module

public import ERResidualAgreement
public import ERResidualIndependent
public import ERResidualParts
public import ERReportActualD2
@[expose] public section

/-! The full old record can be tested jointly with a resampled fresh word. -/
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


def Resamples {Z₀ Y S : Type} [Fintype Z₀] [Fintype S]
    {rev : A → A} {n h H : ℕ} (π : Stars l A k) (z : Z l)
    (b : SingleStage rev Z₀ Y S (n+z.val) h H)
    (R : Finset S) (V : Z₀ → Prop) (a : ℝ) (v : Z₀ → Fin (z.val+1) → A) :=
  let q := after (prefixLaw (after b.q (keep V)) b.requests n)
    (keep (oldBandEvent (rev:=rev) R b.words b.requests a))
  ∀ F : (OldSlots R → A) → (Fin n → A) → Y → (Fin (z.val+1) → A) → ℝ,
    avg q (fun x => F (keptWord R (b.words x.1)) x.2 (b.label x.1) (v x.1)) =
    avg q (fun x => avg (tagWord π z) (F (keptWord R (b.words x.1)) x.2 (b.label x.1)))

omit [Nonempty A] in
theorem resamples_nominal {hd : 0 < d} {π : Stars l A k} {rev : A → A}
    {j n H : ℕ} {ρ : ℝ} (z : Z l) (b : Buffer hd π rev j (n+z.val) H ρ)
    (r : Slots (j*B l)) (a : ℝ) :
    Resamples π z b.trial (trueNominalStar r z) (physicalNominationGuard z b r) a
      (fun x => physicalFresh r z (b.trial.words x)) := by
  have h : physicalNominationGuard z b r =
      (fun x => (x (nominalMacroAddress r)).1 = z) := physical_type_condition_event r z
  rw [h]
  intro F
  exact fresh_swap hd π (nominalMacroAddress r) z (nominalStarAddress r z) b.trial.requests rev a F

#print axioms resamples_nominal
end Response.ERLower.Macro

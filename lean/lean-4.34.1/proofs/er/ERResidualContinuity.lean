module

public import ERFixedBills
public import ERReportRootTest
public import ERReportJointTransfer
@[expose] public section

/-! Uniform removal of the finite centering error. The compact
moment argument applies to the whole integrand, so the multiplier
can be an arbitrary bounded continuous test on the report channel. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩

theorem uniform_recenter {p₀ : ℝ} (h₀ : 0 < p₀) (f : C(Channel A, ℝ))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ Γ Δ : Channel A, (∀ j,
      |momentRead j Γ - momentRead j Δ| ≤ testSize j * Fintype.card A *
        (tolerance i / (tolerance i + p₀))) → |f Γ - f Δ| < ε := by
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose m hm X Y test fail using h
  let u (n : ℕ) : ProbabilityMeasure (Channel A × Channel A) :=
    ⟨Measure.dirac (X n,Y n),by infer_instance⟩
  have tm : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have t : Tendsto (fun n => tolerance (m n)) atTop (𝓝 0) := tolerance_limit.comp tm
  have r : Tendsto (fun n => tolerance (m n) / (tolerance (m n) + p₀)) atTop (𝓝 0) := by
    simpa only [zero_div] using! t.div (t.add_const p₀) (by simpa using h₀.ne' : (0:ℝ) + p₀ ≠ 0)
  have w (j : A →₀ ℕ) : Tendsto
      (fun n => ∫ x, |momentRead j x.1 - momentRead j x.2| ∂(u n).val) atTop (𝓝 0) := by
    simp only [u,integral_dirac]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n => test n j)
      (by simpa using r.const_mul (testSize j * Fintype.card A))
  have c := continuous_multiplier_drift u w f
  simp only [u,integral_dirac] at c
  obtain ⟨n,hn⟩ := (c.eventually (gt_mem_nhds he)).exists
  exact (fail n).not_gt hn

section Window
variable {I S L W U V : Type} {rev : A → A} {h : ℕ}
  [Fintype I] [Fintype S] [Fintype L] [Fintype W] [Fintype U] [Fintype V]
  [Nonempty A] [Nonempty I] [Nonempty S]
  (M : SingleWindowData rev I S L W U V h)

def uncentered (q : Probe.Law W) : Channel A :=
  jointChannel (fun _ : Unit => uniform I) (fun _ => q)
    (fun _ i w => M.words w (M.numbering i)) ()

omit [Fintype S] [Fintype L] [Nonempty A] [Nonempty S] in
theorem uncentered_moment (j : A →₀ ℕ) (q : Probe.Law W) :
    momentRead j (uncentered M q) = empiricalRootRead M j q := by
  rw [momentRead,uncentered,jointChannel,atoms_read]
  rfl

end Window
#print axioms uniform_recenter
end Response.ERLower.Macro

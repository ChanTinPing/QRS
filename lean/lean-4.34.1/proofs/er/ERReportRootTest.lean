module

public import ERReportSample
public import ERReportStability
@[expose] public section

/-! Connect the left side of the fixed-report residual to the true
uniform-hole posterior read, including the finite centering error. -/
open scoped Classical BigOperators BoundedContinuousFunction
open MeasureTheory Finset Response.ER Response.ER.Probe Response.ER.Pins Response.SATGraph
noncomputable section
namespace Response.ERLower.ReportFixed

variable {A I S L W U V : Type} {rev : A → A} {h : ℕ}
  [Fintype A] [Fintype I] [Fintype S] [Fintype L] [Fintype W] [Fintype U] [Fintype V]
  [Nonempty A] [Nonempty I] [Nonempty S]
  (M : SingleWindowData rev I S L W U V h) (p : Probe.Law A)
  {ρ p₀ : ℝ} (near : M.RelativeStock p ρ)
  (hρ : 0 ≤ ρ) (h₀ : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ p.w a)

def empiricalRootRead (j : A →₀ ℕ) (q : Probe.Law W) : ℝ :=
  avg (uniform I) (fun i => clippedMonomial j (M.empirical q i).w)

theorem empiricalRootRead_moment_error (j : A →₀ ℕ) (q : Probe.Law W) :
    |momentRead j (physicalChannel M p near hρ h₀ hp₀ q) - empiricalRootRead M j q| ≤
      testSize j * Fintype.card A * (ρ / (ρ + p₀)) := by
  unfold momentRead physicalChannel centeredChannel empiricalRootRead
  rw [atoms_read]
  refine (abs_avg_sub _ _ _).trans ?_
  rw [← avg_const (uniform I) (testSize j * Fintype.card A * (ρ / (ρ + p₀)))]
  apply Probe.mono
  intro i
  change |clippedMonomial j (M.entry p near hρ h₀ hp₀ q i) - clippedMonomial j (M.empirical q i).w| ≤ _
  refine (clippedMonomial_variation j _ _).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (testSize_pos j).le
  calc
    _ ≤ ∑ _a : A, ρ / (ρ + p₀) := by
      apply sum_le_sum
      intro a _
      rw [abs_sub_comm]
      exact Centered.distance (uniform I) p _ _ _ i a
    _ = _ := by simp

theorem multiplier_empiricalRootRead_error (j : A →₀ ℕ) (q : Probe.Law W)
    (g : (Channel A) →ᵇ ℝ) :
    |g (physicalChannel M p near hρ h₀ hp₀ q) *
      momentRead j (physicalChannel M p near hρ h₀ hp₀ q) -
      g (physicalChannel M p near hρ h₀ hp₀ q) * empiricalRootRead M j q| ≤
      ‖g‖ * (testSize j * Fintype.card A * (ρ / (ρ + p₀))) := by
  rw [← mul_sub,abs_mul]
  exact mul_le_mul (Real.norm_eq_abs _ ▸ g.norm_coe_le_norm _)
    (empiricalRootRead_moment_error M p near hρ h₀ hp₀ j q) (abs_nonneg _) (norm_nonneg _)

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.multiplier_empiricalRootRead_error

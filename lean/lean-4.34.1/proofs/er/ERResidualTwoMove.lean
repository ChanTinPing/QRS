module

public import ERResidualRestoredMoment
public import ERResidualModulus
@[expose] public section

/-! Uniform motion of both terms on the same short experiment. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩


theorem point_move {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (g : (Channel A) →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ Γ Δ : Channel A, (∀ j,
      |momentRead j Γ - momentRead j Δ| ≤ testSize j * e i) → |g Γ - g Δ| < ε := by
  filter_upwards [uniform_move he g.toContinuousMap hε] with i h
  intro Γ Δ b
  let μ : ProbabilityMeasure (Channel A × Channel A) := ⟨Measure.dirac (Γ,Δ),by infer_instance⟩
  have r := h μ (fun j => by simpa only [μ,integral_dirac] using b j)
  simp only [μ,integral_dirac] at r
  exact r

def holeRate (l t i : ℕ) := 2 * ((t:ℝ)+1) / reserveSlots l i

theorem rate_zero (l t : ℕ) : Tendsto (holeRate l t) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => (reserveSlots l i:ℝ)) atTop atTop :=
    tendsto_atTop_mono (clip_reserve l) ((tendsto_pow_atTop (by decide : 18 ≠ 0)).comp clip_top)
  exact tendsto_const_nhds.div_atTop ht

theorem move_both (l t : ℕ) (a : A →₀ ℕ) (g f : (Channel A) →ᵇ ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ Γ Δ : Channel A, (∀ j,
      |momentRead j Γ - momentRead j Δ| ≤ testSize j * holeRate l t i) →
      ∀ x : A → ℝ, |(clippedMonomial a x * g Γ - f Γ) -
        (clippedMonomial a x * g Δ - f Δ)| ≤ ε := by
  have ht := testSize_pos a
  filter_upwards [point_move (rate_zero l t) g
    (div_pos (half_pos he) ht),point_move (rate_zero l t) f (half_pos he)] with i hg hf
  intro Γ Δ h x
  rw [sub_sub_sub_comm,← mul_sub]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have hg' := (lt_div_iff₀ ht).mp (hg Γ Δ h)
  linarith only [mul_le_mul_of_nonneg_right (clipped_size a x) (abs_nonneg (g Γ - g Δ)),hg',hf Γ Δ h]

#print axioms move_both
end Response.ERLower.Macro

module

public import ERResidualPaid
@[expose] public section

/-! Uniform weak stability of any bounded continuous multiplier.
The row and pin probability spaces can change at every host size. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩

open Real
theorem uniform_move {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (g : C(Channel A,ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ μ : ProbabilityMeasure (Channel A × Channel A), (∀ j,
      (∫ x, |momentRead j x.1 - momentRead j x.2| ∂μ.val) ≤ testSize j * e i) →
      (∫ x, |g x.1 - g x.2| ∂μ.val) < ε := by
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose m hm u tests fail using h
  have tm : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have w (j : A →₀ ℕ) : Tendsto
      (fun n => ∫ x, |momentRead j x.1 - momentRead j x.2| ∂(u n).val) atTop (𝓝 0) :=
    squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => tests n j)
      (by simpa only [mul_zero,Function.comp_apply] using (he.comp tm).const_mul (testSize j))
  obtain ⟨n,hn⟩ := ((continuous_multiplier_drift u w g).eventually (gt_mem_nhds hε)).exists
  exact (fail n).not_gt hn

theorem paid_modulus {d : ℝ} (hd : 0 < d) (l : ℕ) {C : ℝ} (hC : 0 < C)
    (g : C(Channel A,ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ n ≤ N d l i, ∀ μ : ProbabilityMeasure (Channel A × Channel A),
      (∀ j, (∫ x, |momentRead j x.1 - momentRead j x.2| ∂μ.val) ≤
        testSize j * (Fintype.card A * (C * √(√(((Fintype.card (Slots (n*B l) × A):ℝ) /
          reserveSlots l i) / depths i))))) →
      (∫ x, |g x.1 - g x.2| ∂μ.val) < ε := by
  have lim : Tendsto (fun i => (Fintype.card A:ℝ)*(C * √(√((clipScale i)⁻¹^4)))) atTop (𝓝 0) := by
    simpa using ((((clip_top.inv_tendsto_atTop.pow 4).sqrt.sqrt).const_mul C).const_mul
      (Fintype.card A:ℝ))
  filter_upwards [uniform_move lim g hε,clip_balance hd A l] with i step bound
  intro n hn μ u
  apply step μ
  intro j
  have pos : 0 < (depths i:ℝ) := by exact_mod_cast (depth_bounds l i).1
  apply (u j).trans
  apply mul_le_mul_of_nonneg_left _ (testSize_pos j).le
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply sqrt_le_sqrt
  apply sqrt_le_sqrt
  rw [div_le_iff₀ pos,mul_comm _ (depths i:ℝ)]
  exact bound n hn

#print axioms paid_modulus
end Response.ERLower.Macro

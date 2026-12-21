module

public import SATEnergyOneLayerMarkovBudget
public import SATEnergyReadFiltration
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
@[expose] public section

/-! L¹ allows replacing the full continuation by a different coarse
candidate at each depth. The price is the actual same-world L¹ error
before conditioning, plus the martingale approximation for one fixed
full-data probe. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter
namespace Response.SATModel.EnergyBridge

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

theorem condExp_L1_perturbation (μ : Measure Ω) [IsFiniteMeasure μ]
    (m n : MeasurableSpace Ω) (F G : Ω→ℝ) (hF : Integrable F μ) (hG : Integrable G μ) :
    eLpNorm (μ[F|m]-μ[G|n]) 1 μ ≤
      eLpNorm (F-G) 1 μ + eLpNorm (μ[G|m]-μ[G|n]) 1 μ := by
  let A := μ[F|m]-μ[G|m]
  let B := μ[G|m]-μ[G|n]
  have hEq : μ[F|m]-μ[G|n]=A+B := by funext x; simp [A,B]
  have hd : eLpNorm A 1 μ≤eLpNorm (F-G) 1 μ := by
    calc
      _ = eLpNorm (μ[F-G|m]) 1 μ := eLpNorm_congr_ae (condExp_sub hF hG m).symm
      _ ≤ _ := eLpNorm_condExp_le_eLpNorm _ le_rfl
  rw [hEq]
  exact (eLpNorm_add_le le_rfl).trans (add_le_add hd le_rfl)

theorem nested_condExp_perturbed_limit (μ : Measure Ω) [IsFiniteMeasure μ]
    (R : Filtration ℕ mΩ) (F : ℕ→Ω→ℝ) (G : Ω→ℝ)
    (hF : ∀ d,Integrable (F d) μ) (hG : Integrable G μ)
    (hlim : Tendsto (fun d=>eLpNorm (F d-G) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun d=>eLpNorm (μ[F d|R d]-μ[G|⨆ j,R j]) 1 μ) atTop (𝓝 0) := by
  have hG' := MeasureTheory.tendsto_eLpNorm_condExp (μ:=μ) (ℱ:=R) G
  have hU := hlim.add hG'
  simp only [zero_add] at hU
  exact ENNReal.tendsto_nhds_zero.mpr (fun e he=>
    ((ENNReal.tendsto_nhds_zero.mp hU) e he).mono (fun d hd=>
      (condExp_L1_perturbation μ (R d) (⨆ j,R j) (F d) G (hF d) hG).trans hd))

#print axioms condExp_L1_perturbation
#print axioms nested_condExp_perturbed_limit
end Response.SATModel.EnergyBridge

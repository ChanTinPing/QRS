module

public import SATEnergyEntropyIntegral
public import SATEnergyTrueEdgeReadFiltration
@[expose] public section

/-! No cutoff-dependent report alphabet enters the four-state entropy
change. The filtration here omits the bits themselves. -/
noncomputable section
open scoped Classical Topology MeasureTheory ENNReal
open Finset MeasureTheory Filter
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge

namespace Prediction
variable {I X : Type} [Fintype I] {m : MeasurableSpace X} [mX : MeasurableSpace X] (μ : Measure X)
  (f : I → X → ℝ)
def predict (m : MeasurableSpace X) (x : X) (i : I) := μ[f i | m] x

variable {μ f} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem rows (hf : ∀ i, 0 ≤ᵐ[μ] (f i)) :
    Rows μ (predict μ f m) :=
  ⟨ae_all_iff.mpr fun i => condExp_nonneg (hf i),fun _ => integrable_condExp⟩

theorem total (h : m ≤ mX) (hi : ∀ i, Integrable (f i) μ)
    (hs : ∀ x, ∑ i, f i x = 1) : mass μ (predict μ f m) = 1 := by
  unfold mass predict
  rw [integral_finsetSum _ (fun i _ => integrable_condExp)]
  simp_rw [integral_condExp h]
  rw [←integral_finsetSum _ (fun i _ => hi i)]
  simp [hs]

theorem limit (F : Filtration ℕ mX) (hi : ∀ i, Integrable (f i) μ)
    (hf : ∀ i, 0 ≤ᵐ[μ] (f i)) (hs : ∀ x, ∑ i, f i x = 1) :
    Tendsto (fun n => H μ (predict μ f (F n))) atTop
      (𝓝 (H μ (predict μ f (⨆ n, F n)))) := by
  apply entropy_limit (fun n => rows hf) (rows hf)
    (fun n => total (F.le n) hi hs) (total (iSup_le fun n => F.le n) hi hs)
  intro i
  have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_eLpNorm_condExp (μ:=μ) (ℱ:=F) (f i))
  rw [ENNReal.toReal_zero] at hh
  refine hh.congr fun n => ?_
  let g := μ[f i | F n] - μ[f i | (⨆ n, F n)]
  have hg : Integrable g μ := integrable_condExp.sub integrable_condExp
  exact ((congrArg ENNReal.toReal (eLpNorm_one_eq_lintegral_eNorm hg.1)).trans
    (integral_norm_eq_lintegral_eNorm hg.1).symm).trans (integral_congr_ae
      (ae_of_all _ fun x => Real.norm_eq_abs _))

end Prediction

abbrev BareCodes (n : ℕ) := (k : Fin (n+1)) → BareEdgeLevel k.val
def bareCode (n : ℕ) (w : LiteralEdgeWorld) : BareCodes n := (literalEdgeReport n w).1
theorem bare_meas (n) : Measurable (bareCode n) :=
  measurable_fst.comp (literalEdgeReport_measurable n)
theorem bare_more (i j : ℕ) (h : i ≤ j) :
    ∃ p : BareCodes j → BareCodes i, bareCode i = p ∘ bareCode j :=
  ⟨fun c k => c (k.castLE (Nat.succ_le_succ h)),rfl⟩
def bareFilter := countableReadFiltration bareCode bare_meas bare_more

def colour (i : Bool × Bool) (w : LiteralEdgeWorld) : ℝ :=
  if literalEdgeBits w = i then 1 else 0

theorem edge_four_state :
    Tendsto (fun n => H rootedClauseWarningLaw
      (Prediction.predict rootedClauseWarningLaw colour (bareFilter n))) atTop
      (𝓝 (H rootedClauseWarningLaw
        (Prediction.predict rootedClauseWarningLaw colour (⨆ n, bareFilter n)))) := by
  let _ : IsProbabilityMeasure rootedClauseWarningLaw := ⟨by
    have h := congrArg (fun μ : Measure BareTriple => μ Set.univ) rootedClauseBare_preserved
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ] at h
    exact h.trans (show clauseBareLaw Set.univ=1 from measure_univ)⟩
  apply Prediction.limit bareFilter
  · intro i
    rw [show colour i = (literalEdgeBits ⁻¹' {i}).indicator (fun _ => (1:ℝ)) by
      funext w; simp [Set.indicator,colour]]
    exact (integrable_const (μ:=rootedClauseWarningLaw) (1:ℝ)).indicator
        (literalEdgeBits_measurable (measurableSet_singleton i))
  · intro i
    exact ae_of_all _ fun w => by unfold colour; split <;> norm_num
  · intro w
    simp [colour]

#print axioms edge_four_state
end Response.SATModel.ReverseReport.Cavity

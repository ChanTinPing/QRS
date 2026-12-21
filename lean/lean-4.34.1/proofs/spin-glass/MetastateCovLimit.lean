module

public import MetastateCovSwap
public import MetastateJoint
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
@[expose] public section

/-!
# Joint weak limits under a finite resampling

We adjoin a full independent sample and remember the entries displaced
in the resampling. The two descriptions of the finite joint law then
coincide exactly. Both maps on the enlarged space are continuous.
-/

namespace FVGibbs.Metastate
open MeasureTheory ProbabilityTheory Filter FVExterior BoundaryGap
open InfiniteExterior (Ω)
open scoped Topology ENNReal ProbabilityTheory
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {β σ : ℝ} {j : Selection} {T : Finset Key → Ω → Ω → State → State}
    {u : ℕ → ℕ} {ρ : ProbabilityMeasure (Ω × State)}

def moved (F : Finset Key) (z : (Ω × State) × Ω) : (Ω × Ω) × State :=
  (exchange F (z.1.1, z.2), z.1.2)

def weighted (T : Finset Key → Ω → Ω → State → State) (F : Finset Key)
    (z : (Ω × State) × Ω) : (Ω × Ω) × State :=
  ((z.1.1, z.2), T F z.1.1 z.2 z.1.2)

theorem continuous_moved (F : Finset Key) : Continuous (moved F) :=
  ((continuous_exchange F).comp (continuous_fst.fst.prodMk continuous_snd)).prodMk
    continuous_fst.snd

theorem Act.continuous_weighted (ha : Act β σ j T) (F : Finset Key) :
    Continuous (weighted T F) :=
  (continuous_fst.fst.prodMk continuous_snd).prodMk (ha.cont F)

private theorem augmented (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β σ : ℝ) (j : Selection) (n : ℕ) :
    (joint ν β σ j n : Measure (Ω × State)).prod (μ ν) =
      ((μ ν).prod (μ ν)).map (fun z => ((z.1,plus β σ j n z.1),z.2)) := by
  have h := Measure.map_prod_map (μ ν) (μ ν)
    (measurable_id.prodMk (measurable_plus β σ j n)) measurable_id
  rw [Measure.map_id] at h
  exact h

theorem Act.exchange_laws (ha : Act β σ j T) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (F : Finset Key) : ∀ᶠ n in atTop,
    ((joint ν β σ j n : Measure (Ω × State)).prod (μ ν)).map (weighted T F) =
      ((joint ν β σ j n : Measure (Ω × State)).prod (μ ν)).map (moved F) := by
  filter_upwards [ha.law F] with n hn
  let f (z : Ω × Ω) := ((z.1,plus β σ j n z.1),z.2)
  have hf : Measurable f :=
    (measurable_fst.prodMk ((measurable_plus _ _ _ _).comp measurable_fst)).prodMk measurable_snd
  have he : weighted T F ∘ f = (moved F ∘ f) ∘ exchange F := by
    funext z
    change (z, T F z.1 z.2 (plus β σ j n z.1)) =
      (exchange F (exchange F z), plus β σ j n (resample F z.1 z.2))
    rw [exchange_twice, hn]
  rw [augmented]
  change (Measure.map f _).map _ = (Measure.map f _).map _
  rw [Measure.map_map (ha.continuous_weighted F).measurable hf,
    Measure.map_map (continuous_moved F).measurable hf, he,
    ← Measure.map_map ((continuous_moved F).measurable.comp hf) (continuous_exchange F).measurable,
    (exchange_preserving ν F).map_eq]

theorem exchange_limit (hu : StrictMono u)
    (ht : Tendsto (fun n => joint ν β σ j (u n)) atTop (𝓝 ρ)) (ha : Act β σ j T)
    (F : Finset Key) :
    ((ρ : Measure (Ω × State)).prod (μ ν)).map (weighted T F) =
      ((ρ : Measure (Ω × State)).prod (μ ν)).map (moved F) := by
  let π : ProbabilityMeasure Ω := ⟨μ ν, inferInstance⟩
  have hπ : (π : Measure Ω) = μ ν := rfl
  have hp : Tendsto (fun n => (joint ν β σ j (u n)).prod π) atTop (𝓝 (ρ.prod π)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      (ht.prodMk_nhds (tendsto_const_nhds (x := π)))
  have hw := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp
    (ha.continuous_weighted F)
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp (continuous_moved F)
  have h : (ρ.prod π).map (weighted T F) = (ρ.prod π).map (moved F) := by
    refine tendsto_nhds_unique hw (hm.congr' ?_)
    filter_upwards [hu.tendsto_atTop.eventually (ha.exchange_laws ν F)] with n hn
    apply Subtype.ext
    simpa only [ProbabilityMeasure.val_eq_to_measure, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_prod, hπ] using hn.symm
  simpa only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod, hπ]
    using congrArg ProbabilityMeasure.toMeasure h

end
end FVGibbs.Metastate

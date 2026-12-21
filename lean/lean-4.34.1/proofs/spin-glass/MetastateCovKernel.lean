module

public import MetastateCovLimit
@[expose] public section

/-!
# Conditional laws after adjoining an independent copy

The first description maps the conditional distribution by the
continuous finite reweighting. The second evaluates it after exchanging
the old and new coordinates. Uniqueness of disintegration compares
these descriptions on the product of the two disorder spaces.
-/

namespace FVGibbs.Metastate
open MeasureTheory ProbabilityTheory Filter FVExterior BoundaryGap
open InfiniteExterior (Ω)
open scoped Topology ENNReal ProbabilityTheory
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {β σ : ℝ} {j : Selection} {T : Finset Key → Ω → Ω → State → State}
    {u : ℕ → ℕ} {ρ : ProbabilityMeasure (Ω × State)}

private def arrange (z : (Ω × State) × Ω) : (Ω × Ω) × State := ((z.1.1,z.2),z.1.2)

private theorem meas_arrange : Measurable arrange :=
  (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd

private theorem arranged (hρ : (ρ : Measure (Ω × State)).fst = μ ν) :
    ((ρ : Measure (Ω × State)).prod (μ ν)).map arrange =
      ((μ ν).prod (μ ν)) ⊗ₘ Kernel.prodMkRight Ω (ρ : Measure (Ω × State)).condKernel := by
  let κ := (ρ : Measure (Ω × State)).condKernel
  have hd : (ρ : Measure (Ω × State)) = (μ ν) ⊗ₘ κ := by
    rw [← hρ]
    exact (Measure.disintegrate _ _).symm
  ext S hS
  rw [Measure.map_apply meas_arrange hS, Measure.prod_apply_symm (meas_arrange hS),
      Measure.compProd_apply hS, lintegral_prod_symm _
        (Kernel.measurable_kernel_prodMk_left hS).aemeasurable]
  refine lintegral_congr fun y => ?_
  conv_lhs => rw [hd]
  exact Measure.compProd_apply (measurable_prodMk_right (meas_arrange hS))

private def action (T : Finset Key → Ω → Ω → State → State) (F : Finset Key)
    (z : (Ω × Ω) × State) := T F z.1.1 z.1.2 z.2

private theorem Act.meas_action (ha : Act β σ j T) (F : Finset Key) :
    Measurable (action T F) :=
  (ha.cont F).measurable.comp
    ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)

theorem Act.meas_state (ha : Act β σ j T) (F : Finset Key) (ω s : Ω) :
    Measurable (T F ω s) := (ha.meas_action F).comp (measurable_prodMk_left (x := (ω,s)))

private def weightedKernel (κ : Kernel Ω State)
    (T : Finset Key → Ω → Ω → State → State) (F : Finset Key) : Kernel (Ω × Ω) State :=
  (Kernel.id ×ₖ Kernel.prodMkRight Ω κ).map (action T F)

private theorem weighted_apply (κ : Kernel Ω State) [IsMarkovKernel κ]
    (ha : Act β σ j T) (F : Finset Key) (z : Ω × Ω) :
    weightedKernel κ T F z = (κ z.1).map (T F z.1 z.2) := by
  rw [weightedKernel, Kernel.map_apply _ (ha.meas_action F), Kernel.prod_apply,
    Kernel.id_apply, Measure.dirac_prod, Measure.map_map (ha.meas_action F) measurable_prodMk_left]
  rfl

private theorem weighted_law (hρ : (ρ : Measure (Ω × State)).fst = μ ν)
    (ha : Act β σ j T) (F : Finset Key) :
    ((ρ : Measure (Ω × State)).prod (μ ν)).map (weighted T F) =
      ((μ ν).prod (μ ν)) ⊗ₘ weightedKernel (ρ : Measure (Ω × State)).condKernel T F := by
  let κ := (ρ : Measure (Ω × State)).condKernel
  have hmk : IsMarkovKernel (weightedKernel κ T F) :=
    ⟨fun z => by
      rw [weighted_apply _ ha]
      exact (Measure.isProbabilityMeasure_map_iff (ha.meas_state _ _ _).aemeasurable).mpr inferInstance⟩
  let A := fun z : (Ω × Ω) × State => (z.1, action T F z)
  have hA : Measurable A := measurable_fst.prodMk (ha.meas_action F)
  change (Measure.map (A ∘ arrange) _) = _ ⊗ₘ weightedKernel κ T F
  rw [← Measure.map_map hA meas_arrange, arranged hρ]
  ext S hS
  rw [Measure.map_apply hA hS, Measure.compProd_apply (hA hS), Measure.compProd_apply hS]
  refine lintegral_congr fun z => ?_
  rw [weighted_apply _ ha, Measure.map_apply (ha.meas_state _ _ _) (measurable_prodMk_left hS)]
  rfl

private theorem moved_law (hρ : (ρ : Measure (Ω × State)).fst = μ ν) (F : Finset Key) :
    ((ρ : Measure (Ω × State)).prod (μ ν)).map (moved F) =
      ((μ ν).prod (μ ν)) ⊗ₘ
        ((ρ : Measure (Ω × State)).condKernel.comap _ (continuous_resample F).measurable) := by
  let κ := (ρ : Measure (Ω × State)).condKernel
  let R := κ.comap _ (continuous_resample F).measurable
  let A := fun z : (Ω × Ω) × State => (exchange F z.1, z.2)
  have hA : Measurable A :=
    ((continuous_exchange F).measurable.comp measurable_fst).prodMk measurable_snd
  change (Measure.map (A ∘ arrange) _) = _ ⊗ₘ R
  rw [← Measure.map_map hA meas_arrange, arranged hρ]
  ext S hS
  rw [Measure.map_apply hA hS, Measure.compProd_apply (hA hS), Measure.compProd_apply hS,
    ← (exchange_preserving ν F).lintegral_comp
      (Kernel.measurable_kernel_prodMk_left (κ := R) hS)]
  refine lintegral_congr fun z => ?_
  have hh : R (exchange F z) = κ z.1 := by
    change κ (exchange F (exchange F z)).1 = κ z.1
    rw [exchange_twice]
  rw [hh]
  rfl

/-- For each specified finite resampling, transport the full conditional
law of the limiting state, almost surely in both disorder samples. -/
theorem covariance (hρ : (ρ : Measure (Ω × State)).fst = μ ν)
    (hu : StrictMono u) (ht : Tendsto (fun n => joint ν β σ j (u n)) atTop (𝓝 ρ))
    (ha : Act β σ j T) (F : Finset Key) :
    let κ := (ρ : Measure (Ω × State)).condKernel
    ∀ᵐ z ∂(μ ν).prod (μ ν), κ (resample F z.1 z.2) = (κ z.1).map (T F z.1 z.2) := by
  let κ := (ρ : Measure (Ω × State)).condKernel
  let A := weightedKernel κ T F
  let B := κ.comap _ (continuous_resample F).measurable
  let P := (μ ν).prod (μ ν)
  have hmk : IsMarkovKernel A :=
    ⟨fun z => by
      rw [show A = weightedKernel κ T F from rfl, weighted_apply _ ha]
      exact (Measure.isProbabilityMeasure_map_iff (ha.meas_state _ _ _).aemeasurable).mpr inferInstance⟩
  have he : P ⊗ₘ A = P ⊗ₘ B :=
    (weighted_law hρ ha F).symm.trans ((exchange_limit hu ht ha F).trans (moved_law hρ F))
  have ha' := eq_condKernel_of_measure_eq_compProd (ρ := P ⊗ₘ B) A
    (by rw [Measure.fst_compProd, he])
  have hb' := eq_condKernel_of_measure_eq_compProd (ρ := P ⊗ₘ B) B
    (by rw [Measure.fst_compProd])
  rw [Measure.fst_compProd] at ha' hb'
  filter_upwards [ha',hb'] with z hz hz'
  exact (hz'.trans hz.symm).trans (weighted_apply κ ha F z)

end
end FVGibbs.Metastate

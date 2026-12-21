module

public import MetastateSupport
@[expose] public section

namespace FVGibbs.Metastate
open MeasureTheory ProbabilityTheory Filter FVExterior BoundaryGap TopologicalSpace
open InfiniteExterior (Ω)
open scoped Topology ENNReal
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {β σ : ℝ} {j : Selection}
  {ρ : ProbabilityMeasure (Ω × State)} {u : ℕ → ℕ}

/-!
# Conditional reversal symmetry

Finite gauges fix any specified list of couplings while reversing the
word moments in a specified list. Passing these finite-dimensional
identities through the weak limit determines the full joint law.
-/

private abbrev Coord := Key ⊕ List ℤ

private def record (z : Ω × State) : Coord → ℝ :=
  Sum.elim z.1 (code z.2)

private theorem continuous_record : Continuous record := by
  refine continuous_pi fun a => ?_
  cases a with
  | inl e => exact (continuous_apply e).comp continuous_fst
  | inr w => exact (continuous_apply w).comp (continuous_code.comp continuous_snd)

private theorem embedding_record : MeasurableEmbedding record := by
  apply continuous_record.measurable.measurableEmbedding
  intro x y he
  exact Prod.ext (funext fun e => congrFun he (.inl e))
    (code_injective (funext fun w => congrFun he (.inr w)))

private def cover : Coord → Finset ℤ
  | .inl e => {e.1,e.2}
  | .inr w => w.toFinset

private def see (F : Finset Coord) (z : Ω × State) : F → ℝ := F.restrict (record z)

private theorem see_cont (F : Finset Coord) : Continuous (see F) :=
  F.continuous_restrict.comp continuous_record

private theorem same_finite_record (hs : 1/2 < σ)
    (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν)
    (hj : Middle j) (β : ℝ) (F : Finset Coord) :
    let U := F.biUnion cover
    ∀ᵐ ω ∂μ ν, ∀ᶠ n in atTop,
      see F (Gauge.flip U ω,plus β σ j n (Gauge.flip U ω)) =
        see F (ω,reverse (plus β σ j n ω)) := by
  intro U
  filter_upwards [FVChaos.words_flip β hs hm hv hj U] with ω hω
  filter_upwards [hω] with n hn
  funext a
  have h : ∀ i ∈ cover a.val, i ∈ U :=
    fun _ hi => Finset.mem_biUnion.mpr ⟨a.val,a.property,hi⟩
  rcases a with ⟨e|w,ha⟩
  · change Gauge.flip U ω e = ω e
    have hi : e.1 ∈ U := h _ (by simp [cover])
    have hi' : e.2 ∈ U := h _ (by simp [cover])
    simp [Gauge.flip,Gauge.sign,hi,hi']
  · change code (plus β σ j n (Gauge.flip U ω)) w = code (reverse (plus β σ j n ω)) w
    rw [code_reverse,code_plus,code_plus]
    exact hn w fun i hi => h i (List.mem_toFinset.mpr hi)

private theorem eq_of_graph {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    [PolishSpace Y] [BorelSpace Y] {f g : Ω × State → Y} {G : Ω → Ω}
    (hf : Continuous f) (hg : Continuous g)
    (hu : StrictMono u) (ht : Tendsto (fun n => joint ν β σ j (u n)) atTop (𝓝 ρ))
    (hG : MeasurePreserving G (μ ν) (μ ν))
    (he : ∀ᵐ ω ∂μ ν, ∀ᶠ n in atTop, f (G ω,plus β σ j n (G ω)) = g (ω,plus β σ j n ω)) :
    (ρ : Measure (Ω × State)).map f = (ρ : Measure (Ω × State)).map g := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => ?_
  let A (n : ℕ) (ω : Ω) := (ω,plus β σ j (u n) ω)
  have ma (n : ℕ) : Measurable (A n) := measurable_id.prodMk (measurable_plus _ _ _ _)
  have conv {r : Ω × State → Y} (hr : Continuous r) {t : Ω → Ω}
      (ht' : MeasurePreserving t (μ ν) (μ ν)) :
      Tendsto (fun n => ∫ ω, φ (r (A n (t ω))) ∂μ ν) atTop
        (𝓝 (∫ z, φ z ∂(ρ : Measure (Ω × State)).map r)) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht hr
    refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h φ).congr fun n => ?_
    change (∫ z, φ z ∂((μ ν).map (A n)).map r) = _
    have me := (φ.continuous.measurable.comp hr.measurable).comp (ma n)
    rw [integral_map hr.measurable.aemeasurable φ.continuous.aestronglyMeasurable,
      integral_map (ma n).aemeasurable (show Measurable (fun x => φ (r x)) from
        φ.continuous.measurable.comp hr.measurable).aestronglyMeasurable]
    exact (congrArg (fun m => ∫ ω, φ (r (A n ω)) ∂m) ht'.map_eq.symm).trans
      (integral_map ht'.measurable.aemeasurable me.aestronglyMeasurable)
  let l (n : ℕ) := fun ω => φ (f (A n (G ω)))
  let r (n : ℕ) := fun ω => φ (g (A n ω))
  have ml (n : ℕ) : Measurable (l n) :=
    φ.continuous.measurable.comp (hf.measurable.comp ((ma n).comp hG.measurable))
  have mr (n : ℕ) : Measurable (r n) :=
    φ.continuous.measurable.comp (hg.measurable.comp (ma n))
  have hdiff : Tendsto (fun n => ∫ ω, l n ω - r n ω ∂μ ν) atTop (𝓝 0) := by
    have hlim : ∀ᵐ ω ∂μ ν, Tendsto (fun n => l n ω - r n ω) atTop (𝓝 0) := by
      filter_upwards [he] with ω hω
      apply tendsto_const_nhds.congr'
      filter_upwards [hu.tendsto_atTop.eventually hω] with n hn
      exact (sub_eq_zero.mpr (congrArg φ hn)).symm
    have hbd (n : ℕ) : ∀ᵐ ω ∂μ ν, ‖l n ω - r n ω‖ ≤ ‖φ‖ + ‖φ‖ :=
      ae_of_all _ fun ω => (norm_sub_le _ _).trans (add_le_add
        (φ.norm_coe_le_norm _) (φ.norm_coe_le_norm _))
    simpa using tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖ + ‖φ‖)
      (fun n => ((ml n).sub (mr n)).aestronglyMeasurable) (integrable_const _) hbd hlim
  refine sub_eq_zero.mp (tendsto_nhds_unique ?_ hdiff)
  refine ((conv hf hG).sub (conv hg (MeasurePreserving.id _))).congr fun n => ?_
  exact (integral_sub
    (Integrable.of_bound (ml n).aestronglyMeasurable ‖φ‖ <| ae_of_all _ fun _ => φ.norm_coe_le_norm _)
    (Integrable.of_bound (mr n).aestronglyMeasurable ‖φ‖ <| ae_of_all _ fun _ => φ.norm_coe_le_norm _)).symm

theorem joint_reversal (hs : 1/2 < σ) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hj : Middle j) (hsym : FVChaos.Symmetric ν)
    (hu : StrictMono u) (ht : Tendsto (fun n => joint ν β σ j (u n)) atTop (𝓝 ρ)) :
    (ρ : Measure (Ω × State)) =
      (ρ : Measure (Ω × State)).map (Prod.map id reverse) := by
  let r : Ω × State → Ω × State := Prod.map id reverse
  have hr : Continuous r := continuous_fst.prodMk (continuous_reverse.comp continuous_snd)
  apply embedding_record.map_injective
  refine ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders ?_ (by simp)
  intro A hA
  obtain ⟨F,U,hU,rfl⟩ := (mem_measurableCylinders _).mp hA
  have he := eq_of_graph (see_cont F) ((see_cont F).comp hr) hu ht
    (FVChaos.preserving hsym (F.biUnion cover)) (same_finite_record hs hm hv hj β F)
  have h : ((ρ : Measure (Ω × State)).map record).map F.restrict =
      (((ρ : Measure (Ω × State)).map r).map record).map F.restrict := by
    have hf : Measurable (F.restrict : (Coord → ℝ) → F → ℝ) := F.continuous_restrict.measurable
    rw [Measure.map_map hf continuous_record.measurable,
      Measure.map_map hf continuous_record.measurable,
      Measure.map_map (hf.comp continuous_record.measurable) hr.measurable]
    exact he
  have hv := congrArg (fun m : Measure (F → ℝ) => m U) h
  simp only [Measure.map_apply (show Measurable (F.restrict : (Coord → ℝ) → F → ℝ) from
    F.continuous_restrict.measurable) hU] at hv
  exact hv

/-- The conditional law itself is reversal-invariant almost surely.
In particular there is no choice between subsequences or between
independent disorder draws in this assertion. -/
theorem conditional_reversal (hs : 1/2 < σ) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hj : Middle j) (hsym : FVChaos.Symmetric ν)
    (hu : StrictMono u) (ht : Tendsto (fun n => joint ν β σ j (u n)) atTop (𝓝 ρ)) :
    let κ := (ρ : Measure (Ω × State)).condKernel
    ∀ᵐ ω ∂μ ν, (κ ω).map reverse = κ ω := by
  intro κ
  have hr := joint_reversal hs hm hv hj hsym hu ht
  have hd : (ρ : Measure (Ω × State)) =
      (ρ : Measure (Ω × State)).fst ⊗ₘ κ.map reverse := by
    rw [Measure.compProd_map continuous_reverse.measurable, Measure.disintegrate]
    exact hr
  rw [← first_marginal ht]
  filter_upwards [eq_condKernel_of_measure_eq_compProd (κ.map reverse) hd] with ω hω
  rwa [← Kernel.map_apply κ continuous_reverse.measurable]

end
end FVGibbs.Metastate

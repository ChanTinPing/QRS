module

public import MetastateJoint
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
@[expose] public section

namespace FVGibbs.Metastate
open MeasureTheory ProbabilityTheory Filter FVExterior BoundaryGap TopologicalSpace
open InfiniteExterior (Ω)
open scoped Topology ENNReal
noncomputable section

/-!
# Fixed first marginal and pathwise support

An arbitrary measurable graph sequence into a compact Polish space has
subsequential joint limits. At any such limit, almost every pair consists
of the original sample and an actual accumulation point for that sample.
No measurable selection of realizing subsequences is needed.
-/

section Graph
variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [PolishSpace Y]

def graph (ν : Measure ℝ) [IsProbabilityMeasure ν] (f : ℕ → Ω → Y) (n : ℕ) :
    ProbabilityMeasure (Ω × Y) :=
  ⟨(μ ν).map (fun ω => (ω, f n ω)), inferInstance⟩

variable {f : ℕ → Ω → Y} {ρ : ProbabilityMeasure (Ω × Y)} {u : ℕ → ℕ}

omit [TopologicalSpace Y] [BorelSpace Y] [PolishSpace Y] in
theorem fst_graph (hf : ∀ n, Measurable (f n)) (n : ℕ) :
    (graph ν f n : Measure (Ω × Y)).fst = μ ν := by
  exact (Measure.fst_map_prodMk measurable_id (hf n)).trans Measure.map_id

theorem graph_limit [CompactSpace Y] (ν : Measure ℝ) [IsProbabilityMeasure ν] (hf : ∀ n, Measurable (f n)) :
    ∃ ρ : ProbabilityMeasure (Ω × Y), ∃ u : ℕ → ℕ, StrictMono u ∧
      Tendsto (fun n => graph ν f (u n)) atTop (𝓝 ρ) := by
  have ht : IsTightMeasureSet {((p : ProbabilityMeasure (Ω × Y)) : Measure (Ω × Y)) |
      p ∈ Set.range (graph ν f)} := by
    apply IsTightMeasureSet.prodMk _ IsTightMeasureSet.of_compactSpace
    refine (isTightMeasureSet_singleton (μ := μ ν)).subset ?_
    rintro _ ⟨_,⟨_,⟨n,rfl⟩,rfl⟩,rfl⟩
    exact Set.mem_singleton_iff.mpr (fst_graph hf n)
  obtain ⟨ρ,_,u,hu,h⟩ := (isCompact_closure_of_isTightMeasureSet ht).tendsto_subseq
    (x := graph ν f) (fun n => subset_closure (Set.mem_range_self n))
  exact ⟨ρ,u,hu,h⟩

theorem fst_graph_limit (hf : ∀ n, Measurable (f n))
    (ht : Tendsto (fun n => graph ν f (u n)) atTop (𝓝 ρ)) :
    (ρ : Measure (Ω × Y)).fst = μ ν := by
  let p : ProbabilityMeasure Ω := ⟨μ ν,inferInstance⟩
  have hp : Tendsto (fun n => (graph ν f (u n)).map Prod.fst) atTop (𝓝 p) := by
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n => ProbabilityMeasure.toMeasure_injective (fst_graph hf _).symm
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ht continuous_fst) hp)

private theorem closed_out (hf : ∀ n, Measurable (f n))
    (ht : Tendsto (fun n => graph ν f (u n)) atTop (𝓝 ρ))
    {V : Set Y} (hV : IsOpen V) (N : ℕ) :
    ∀ᵐ z ∂(ρ : Measure (Ω × Y)), z.2 ∈ V → ∃ n ≥ N, f (u n) z.1 ∈ V := by
  let D := {ω | ∀ n ≥ N, f (u n) ω ∉ V}
  have hd : MeasurableSet D := by
    simp only [D,Set.ofPred_forall]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      (hV.measurableSet.preimage (hf (u n))).compl
  rw [ae_iff]
  apply nonpos_iff_eq_zero.mp
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  rw [zero_add]
  obtain ⟨U,hu,ho,_,he⟩ := hd.exists_isOpen_sdiff_lt (measure_ne_top (μ ν) D)
    (ENNReal.coe_pos.mpr hε).ne'
  have hsub : {z : Ω × Y | ¬ (z.2 ∈ V → ∃ n ≥ N, f (u n) z.1 ∈ V)} ⊆ U ×ˢ V := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := not_imp.mp hz
    exact ⟨hu (show z.1 ∈ D from fun n hn hn' => h₂ ⟨n,hn,hn'⟩), h₁⟩
  refine (measure_mono hsub).trans
    ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht (ho.prod hV)).trans
      (liminf_le_of_frequently_le' (Eventually.frequently ?_)))
  filter_upwards [eventually_ge_atTop N] with n hn
  change ((μ ν).map (fun ω => (ω,f (u n) ω))) (U ×ˢ V) ≤ ε
  rw [Measure.map_apply (show Measurable (fun ω => (ω,f (u n) ω)) from measurable_id.prodMk (hf _)) (ho.prod hV).measurableSet]
  refine (measure_mono ?_).trans he.le
  intro ω hω
  exact ⟨hω.1, fun h => h n hn hω.2⟩

theorem graph_cluster (hf : ∀ n, Measurable (f n))
    (ht : Tendsto (fun n => graph ν f (u n)) atTop (𝓝 ρ)) :
    ∀ᵐ z ∂(ρ : Measure (Ω × Y)), MapClusterPt z.2 atTop (fun n => f (u n) z.1) := by
  have hh : ∀ᵐ z ∂(ρ : Measure (Ω × Y)), ∀ V ∈ countableBasis Y, ∀ N : ℕ,
      z.2 ∈ V → ∃ n ≥ N, f (u n) z.1 ∈ V :=
    (ae_ball_iff (countable_countableBasis _)).mpr fun V hv =>
      ae_all_iff.mpr fun N => closed_out hf ht ((isBasis_countableBasis _).isOpen hv) N
  filter_upwards [hh] with z hz
  apply mapClusterPt_iff_frequently.mpr
  intro U hu
  obtain ⟨V,hv,hzv,hvu⟩ := (isBasis_countableBasis Y).mem_nhds_iff.mp hu
  refine frequently_atTop.mpr fun N => ?_
  obtain ⟨n,hn,h⟩ := hz V hv N hzv
  exact ⟨n,hn,hvu h⟩

end Graph

end
end FVGibbs.Metastate

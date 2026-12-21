module

public import MetastateFlags
@[expose] public section

namespace FVGibbs.Metastate
open MeasureTheory ProbabilityTheory Filter FVExterior BoundaryGap TopologicalSpace
open InfiniteExterior (Ω)
open scoped Topology ENNReal
noncomputable section

/-!
# Almost sure support on Gibbs cluster points

These conclusions hold for any deterministic sequence yielding joint
convergence. A further joint limit retaining countably many Boolean
marks projects to the given joint law. Its typical graph cluster points
are good limits at their own disorder.
-/

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {β σ : ℝ} {j : Selection}
  {ρ : ProbabilityMeasure (Ω × State)} {u : ℕ → ℕ}

theorem joint_limit (ν : Measure ℝ) [IsProbabilityMeasure ν] (β σ : ℝ) (j : Selection) :
    ∃ ρ : ProbabilityMeasure (Ω × State), ∃ u : ℕ → ℕ, StrictMono u ∧
      Tendsto (fun n => joint ν β σ j (u n)) atTop (𝓝 ρ) :=
  graph_limit ν (measurable_plus β σ j)

theorem first_marginal (ht : Tendsto (fun n => joint ν β σ j (u n)) atTop (𝓝 ρ)) :
    (ρ : Measure (Ω × State)).fst = μ ν :=
  fst_graph_limit (u := u) (measurable_plus β σ j) ht

private def forget (z : Ω × Marked) := (z.1,z.2.1)

private theorem forget_cont : Continuous forget :=
  continuous_fst.prodMk (continuous_fst.comp continuous_snd)

private theorem forget_graph (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (β σ : ℝ) (j : Selection) (R : ℕ → Radii) (n : ℕ) :
    (graph ν (marked β σ j R) n).map forget = joint ν β σ j n := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, graph]
  change Measure.map forget ((μ ν).map (fun ω => (ω, marked β σ j R n ω))) = _
  rw [Measure.map_map forget_cont.measurable
    (show Measurable (fun ω => (ω, marked β σ j R n ω)) from
      measurable_id.prodMk (measurable_marked _ _ _ _ _))]
  rfl

private theorem forget_ae {Q : MarkLaw} {P : Ω × State → Prop}
    (h : ∀ᵐ z ∂(Q : Measure (Ω × Marked)), P (forget z)) :
    ∀ᵐ z ∂(Q.map forget : Measure (Ω × State)), P z := by
  let e : Ω × Marked ≃ᵐ (Ω × State) × (ℕ → Bool) := MeasurableEquiv.prodAssoc.symm
  let M := (Q : Measure (Ω × Marked)).map e
  have he : ∀ᵐ z ∂M, P z.1 := e.measurableEmbedding.ae_map_iff.mpr h
  have hM : M.fst = (Q.map forget : Measure (Ω × State)) := by
    rw [Measure.fst, ProbabilityMeasure.toMeasure_map]
    unfold M
    rw [Measure.map_map measurable_fst e.measurable]
    rfl
  rw [← Measure.disintegrate M M.condKernel] at he
  rw [← hM]
  exact (Measure.ae_ae_of_ae_compProd he).mono fun z hz => hz.exists.choose_spec

theorem joint_good (hj : Middle j) (hb : TailBound ν β σ j)
    (hu : StrictMono u) (ht : Tendsto (fun n => joint ν β σ j (u n)) atTop (𝓝 ρ)) :
    ∀ᵐ z ∂(ρ : Measure (Ω × State)), IsGoodLimit β σ j z.1 z.2 := by
  have : PolishSpace Marked := by constructor
  choose R hR hs using choose_radii_small hb
  obtain ⟨Q,v,hv,hq⟩ := graph_limit ν (f := fun n => marked β σ j R (u n))
    (fun n => measurable_marked _ _ _ _ _)
  have hq' : Tendsto (fun n => graph ν (marked β σ j R) ((u ∘ v) n)) atTop (𝓝 Q) := hq
  have he : Q.map forget = ρ := by
    have ht' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hq' forget_cont
    simp only [forget_graph] at ht'
    exact tendsto_nhds_unique ht' (ht.comp hv.tendsto_atTop)
  rw [← he]
  apply forget_ae
  filter_upwards [graph_cluster (measurable_marked _ _ _ _) hq',hit_mark hs hq'] with z hc hh
  exact mark_good hj hR (hu.comp hv) hc hh

theorem conditional_gibbs (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hs : 1/2 < σ) (hj : Middle j) (hb : TailBound ν β σ j)
    (hu : StrictMono u) (ht : Tendsto (fun n => joint ν β σ j (u n)) atTop (𝓝 ρ)) :
    ∀ᵐ ω ∂μ ν, ∀ᵐ p ∂(ρ : Measure (Ω × State)).condKernel ω,
      IsLimit β σ j ω p ∧ Gibbs β σ ω p := by
  have h := joint_good hj hb hu ht
  have hd : μ ν ⊗ₘ (ρ : Measure (Ω × State)).condKernel = (ρ : Measure (Ω × State)) := by
    rw [← first_marginal ht]
    exact Measure.disintegrate _ _
  rw [← hd] at h
  filter_upwards [Measure.ae_ae_of_ae_compProd h,finite_balance hs hm hv β j] with ω hω hbal
  filter_upwards [hω] with p hp
  obtain ⟨hf,hb'⟩ := limit_balance hj hp hbal
  exact ⟨hp.isLimit,gibbs_of_balance hf hb'⟩

end
end FVGibbs.Metastate

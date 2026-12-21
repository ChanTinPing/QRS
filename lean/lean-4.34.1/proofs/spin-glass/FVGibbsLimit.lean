module

public import FVGibbsStable
@[expose] public section

/-!
# Samplewise selection of asymmetric weak limits

The subsequence may depend on the disorder. The original exhaustion,
the radii and the probability-one statement are all fixed in advance.
-/

namespace FVGibbs
open MeasureTheory Filter FVExterior BoundaryGap SpinReweight Real
open InfiniteExterior (Ω)
open scoped Topology
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {β σ : ℝ} {j : Selection}
  {R : Radii} {ω : Ω} {p : State}

theorem IsGoodLimit.isLimit (hg : IsGoodLimit β σ j ω p) : IsLimit β σ j ω p := by
  obtain ⟨u,hu,ht,_⟩ := hg
  exact ⟨u,hu,ht⟩

private theorem from_good (hj : Middle j) (hR : ∀ i t, t ≤ R i t)
    {u : ℕ → ℕ} (hu : StrictMono u) {K : ℕ} (hg : ∀ n, ω ∈ good β σ j R K (u n))
    (ht : Tendsto (fun n => plus β σ j (u n) ω) atTop (𝓝 p)) :
    IsGoodLimit β σ j ω p := by
  refine ⟨u,hu,ht,?_⟩
  intro i ε δ hε hδ B
  have ht' : Tendsto (fun t => (K:ℝ) * tol t) atTop (𝓝 0) := by
    simpa only [mul_zero] using tol_limit.const_mul (K:ℝ)
  obtain ⟨t,htK,htB,he,hd⟩ := ((eventually_ge_atTop K).and
    ((eventually_ge_atTop B).and ((tol_limit.eventually (gt_mem_nhds hε)).and
      (ht'.eventually (gt_mem_nhds hδ))))).exists
  refine ⟨R i t,htB.trans (hR i t),?_⟩
  filter_upwards [hu.tendsto_atTop.eventually (eventually_atTop.mpr (exhaust hj i))] with n hn
  have sub : bad β σ ω i (R i t) ε ⊆ bad β σ ω i (R i t) (tol t) := by
    rintro s ⟨m,h₁,h₂⟩
    exact ⟨m,h₁,lt_trans he h₂⟩
  exact (measureReal_mono sub (measure_ne_top (plus β σ j (u n) ω : Measure Config) _)).trans
    ((hg n i hn t htK).trans hd.le)

private theorem discrepancy (hj : Middle j) {u : ℕ → ℕ} (hu : StrictMono u)
    (ht : Tendsto (fun n => plus β σ j (u n) ω) atTop (𝓝 p))
    (w : List ℤ) :
    Tendsto (fun n => Local.test β σ j w (u n) ω) atTop
      (𝓝 (code p w - code (reverse p) w)) := by
  have hh := tendsto_code ht w
  rw [code_reverse]
  refine (hh.sub (hh.const_mul ((-1:ℝ)^w.length))).congr' ?_
  filter_upwards [hu.tendsto_atTop.eventually (BoundaryTail.eventually_inside hj w)] with n hn
  rw [Local.test, delta, FVChaos.minus_word hn, code_plus]
  rfl

private theorem select_limit (hj : Middle j) (hR : ∀ i t, t ≤ R i t)
    (hn : ω ∉ Merging β σ j R) :
    ∃ p, IsGoodLimit β σ j ω p ∧ reverse p ≠ p := by
  unfold Merging at hn
  simp only [Set.mem_ofPred_eq, not_forall] at hn
  obtain ⟨K,w,h⟩ := hn
  obtain ⟨ε,hε,hf⟩ : ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n in atTop, ε ≤ |masked β σ j R K w n ω| := by
    by_contra! h'
    apply h
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    simpa only [Real.dist_eq,sub_zero] using h' ε hε
  obtain ⟨v,hv,hh⟩ := extraction_of_frequently_atTop hf
  have hg (n : ℕ) : ω ∈ good β σ j R K (v n) := by
    by_contra hb
    have hw := hh n
    rw [masked, Set.indicator_of_notMem hb, abs_zero] at hw
    exact not_le.mpr hε hw
  obtain ⟨q,u,hu,ht⟩ := compactness (fun n => plus β σ j (v n) ω)
  have hs := hv.comp hu
  refine ⟨q,from_good hj hR hs (fun n => hg (u n)) ht,?_⟩
  intro he
  have ht' := (discrepancy hj hs ht w).abs
  have hle := ge_of_tendsto ht' (Eventually.of_forall (fun n => by
    have hl := hh (u n)
    rw [masked, Set.indicator_of_mem (hg (u n))] at hl
    exact hl))
  rw [he,sub_self,abs_zero] at hle
  exact not_le.mpr hε hle

theorem good_limit (hj : Middle j)
    (he : ∀ᶠ n in atTop, 2 ≤ ∫ ω, WeakUniqueness.contrast project β σ j n ω ^ 2 ∂μ ν)
    (htail : TailBound ν β σ j) :
    ∀ᵐ ω ∂μ ν, ∃ p, IsGoodLimit β σ j ω p ∧ reverse p ≠ p := by
  obtain ⟨R,hR,hgood⟩ := choose_radii htail
  exact (nonmerging hj he hR hgood).mono fun _ h => select_limit hj hR h

end
end FVGibbs

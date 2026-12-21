module

public import MetastateGraph
@[expose] public section

namespace FVGibbs.Metastate
open MeasureTheory ProbabilityTheory Filter FVExterior BoundaryGap TopologicalSpace
open InfiniteExterior (Ω)
open scoped Topology ENNReal NNReal
noncomputable section

/-!
# Boolean marks for good volumes

Each mark has its own deterministic sequence of radii. The probability
of missing the k-th mark is bounded uniformly over the volume by 1/(k+1).
Consequently a limit of the marked laws has some successful mark almost
surely. For an actual graph cluster point its corresponding subsequence
inherits all the estimates for that mark.
-/

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {β σ : ℝ} {j : Selection}

theorem choose_radii_small (hb : TailBound ν β σ j) (k : ℕ) :
    ∃ R : Radii, (∀ i t, t ≤ R i t) ∧ ∀ n, μ ν (good β σ j R 1 n)ᶜ ≤ ENNReal.ofReal (tol k) := by
  obtain ⟨a,ha,hs⟩ := ENNReal.exists_pos_sum_of_countable
    (ENNReal.ofReal_pos.mpr (tol_pos k)).ne' (ℤ × ℕ)
  have pick (i : ℤ) (t : ℕ) := hb i (tol t) (tol t * (a (i,t):ℝ)) (tol_pos t)
    (mul_pos (tol_pos t) (NNReal.coe_pos.mpr (ha _)))
  choose S hS using pick
  let R : Radii := fun i t => max t (S i t)
  refine ⟨R, fun _ _ => le_max_left _ _, ?_⟩
  intro n
  let A := fun p : ℤ × ℕ =>
    {ω | p.1 ∈ block j n ∧ tol p.2 ≤ risk β σ j n ω p.1 (R p.1 p.2) (tol p.2)}
  have badprob (p : ℤ × ℕ) : μ ν (A p) ≤ (a p : ℝ≥0∞) := by
    rcases p with ⟨i,t⟩
    by_cases h : i ∈ block j n
    · have ht := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all (μ ν) (fun ω => risk_nonneg β σ j n ω i (R i t) (tol t)))
        (integrable_risk β σ j n i (R i t) (tol t)) (tol t)
      have hu := (mul_le_mul_iff_right₀ (tol_pos t)).mp
        (ht.trans (hS i t _ (le_max_right _ _) n h))
      apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top).mp
      simpa only [A,h,true_and,ENNReal.coe_toReal,measureReal_def] using hu
    · simp [A,h]
  have sub : (good β σ j R 1 n)ᶜ ⊆ ⋃ p, A p := by
    intro ω h
    change ¬ ∀ i ∈ block j n, ∀ t ≥ 1, risk β σ j n ω i (R i t) (tol t) ≤ (1:ℕ) * tol t at h
    push Not at h
    obtain ⟨i,hi,t,_,ht⟩ := h
    exact Set.mem_iUnion.mpr ⟨(i,t),hi,by simpa using ht.le⟩
  exact (measure_mono sub).trans ((measure_iUnion_le A).trans
    ((tsum_le_tsum badprob).trans hs.le))
abbrev Marked := State × (ℕ → Bool)
abbrev MarkLaw := ProbabilityMeasure (Ω × Marked)

open scoped Classical in
def marked (β σ : ℝ) (j : Selection) (R : ℕ → Radii) (n : ℕ) (ω : Ω) : Marked :=
  (plus β σ j n ω, fun k => if ω ∈ good β σ j (R k) 1 n then true else false)

variable {R : ℕ → Radii} {v : ℕ → ℕ} {Q : MarkLaw}

theorem measurable_marked (β σ : ℝ) (j : Selection) (R : ℕ → Radii) (n : ℕ) :
    Measurable (marked β σ j R n) := by
  refine (measurable_plus _ _ _ _).prodMk (Measurable.of_eval fun k => ?_)
  exact Measurable.ite (good_measurable β σ j (R k) 1 n) measurable_const measurable_const

theorem hit_mark (hs : ∀ k n, μ ν (good β σ j (R k) 1 n)ᶜ ≤ ENNReal.ofReal (tol k))
    (ht : Tendsto (fun n => graph ν (marked β σ j R) (v n)) atTop (𝓝 Q)) :
    ∀ᵐ z ∂(Q : Measure (Ω × Marked)), ∃ k, z.2.2 k = true := by
  rw [ae_iff]
  apply nonpos_iff_eq_zero.mp
  have hc : Tendsto (fun k => ENNReal.ofReal (tol k)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp tol_limit
  refine ge_of_tendsto hc (Eventually.of_forall fun k => ?_)
  let V := {z : Ω × Marked | z.2.2 k ≠ true}
  have hv : IsOpen V := isOpen_ne_fun
    ((continuous_apply k).comp (continuous_snd.comp continuous_snd)) continuous_const
  refine (measure_mono (s := {z : Ω × Marked | ¬∃ k, z.2.2 k = true}) (t := V) (fun z h e => h ⟨k,e⟩)).trans
    ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hv).trans
      (liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall fun n => ?_))))
  let F := fun ω => (ω, marked β σ j R (v n) ω)
  have hf : Measurable F := measurable_id.prodMk (measurable_marked _ _ _ _ _)
  change ((μ ν).map F) V ≤ _
  rw [Measure.map_apply hf hv.measurableSet]
  refine (measure_mono ?_).trans (hs k (v n))
  intro ω h hω
  exact h (by simp [F,marked,hω])

theorem mark_good {ω : Ω} {p : Marked} (hj : Middle j) (hR : ∀ k i t, t ≤ R k i t)
    (hv : StrictMono v) (hc : MapClusterPt p atTop (fun n => marked β σ j R (v n) ω))
    (hh : ∃ k, p.2 k = true) : IsGoodLimit β σ j ω p.1 := by
  obtain ⟨k,hk⟩ := hh
  obtain ⟨u,hu,ht⟩ := hc.tendsto_subseq
  have hg : ∀ᶠ n in atTop, ω ∈ good β σ j (R k) 1 ((v ∘ u) n) := by
    have hb := (tendsto_pi_nhds.mp (continuous_snd.continuousAt.tendsto.comp ht) k).eventually (isOpen_discrete {true} |>.mem_nhds hk)
    filter_upwards [hb] with n hn
    change (marked β σ j R (v (u n)) ω).2 k = true at hn
    simpa [marked] using hn
  refine ⟨v ∘ u,hv.comp hu,continuous_fst.continuousAt.tendsto.comp ht,?_⟩
  intro i ε δ hε hδ B
  obtain ⟨t,htK,htB,he,hd⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((eventually_ge_atTop B).and ((tol_limit.eventually (gt_mem_nhds hε)).and
      (tol_limit.eventually (gt_mem_nhds hδ))))).exists
  refine ⟨R k i t,htB.trans (hR k i t),?_⟩
  filter_upwards [(hv.comp hu).tendsto_atTop.eventually (eventually_atTop.mpr (exhaust hj i)),
    hg] with n hn hm
  have sub : bad β σ ω i (R k i t) ε ⊆ bad β σ ω i (R k i t) (tol t) := by
    rintro s ⟨m,h₁,h₂⟩
    exact ⟨m,h₁,lt_trans he h₂⟩
  exact (measureReal_mono sub (measure_ne_top (plus β σ j ((v ∘ u) n) ω : Measure Config) _)).trans
    ((hm i hn t htK).trans (by simpa only [Nat.cast_one,one_mul] using hd.le))

end
end FVGibbs.Metastate

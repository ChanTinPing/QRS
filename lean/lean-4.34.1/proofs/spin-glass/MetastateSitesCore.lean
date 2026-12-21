module

public import Metastate
@[expose] public section

namespace FVGibbs.Metastate.Sites
open MeasureTheory ProbabilityTheory Filter FVExterior BoundaryGap Real SpinReweight
open InfiniteExterior (Ω)
open scoped Topology ENNReal
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {β σ : ℝ} {j : Selection}
    {u : ℕ → ℕ} {ρ : JointLaw}

/-!
# Resampling two independent bonds in a joint limit

Two fresh coordinates differ from their prescribed old values with
uniformly positive probability. If a sequence of observables of the same
law tends to the original observable, then the probability of leaving its
zero set goes to zero. No nonatomicity is required.
-/

abbrev Trial := (Ω × State) × Ω
abbrev draws (ρ : JointLaw) (ν : Measure ℝ) := (ρ : Measure (Ω × State)).prod (μ ν)

private theorem spread (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν) :
    ∃ d : ℝ≥0∞, 0 < d ∧ d ≤ 1 ∧ ∀ x : ℝ, d ≤ ν {a | x ≠ a} := by
  have hn : ¬ (∀ᵐ x ∂ν, x = (0 : ℝ)) := by
    intro h
    have he : (∫ x, x^2 ∂ν) = 0 := by
      rw [← integral_zero ℝ ℝ]
      apply integral_congr_ae
      filter_upwards [h] with x hx
      simp [hx]
    exact hv.ne' he
  have hl : 0 < ν {x | x < 0} := by
    by_contra! h
    have h' : ∀ᵐ x ∂ν, 0 ≤ x := by
      rw [ae_iff]
      simpa using le_bot_iff.mp h
    exact hn ((integral_eq_zero_iff_of_nonneg_ae h' hi).mp hm)
  have hr : 0 < ν {x | 0 < x} := by
    by_contra! h
    have h' : ∀ᵐ x ∂ν, 0 ≤ -x := by
      rw [ae_iff]
      simpa using le_bot_iff.mp h
    have hz := (integral_eq_zero_iff_of_nonneg_ae h' hi.neg).mp (by rw [integral_neg, hm, neg_zero])
    exact hn (hz.mono fun x hx => neg_eq_zero.mp hx)
  refine ⟨min (ν {x | x < 0}) (ν {x | 0 < x}), lt_min hl hr,
    (min_le_left _ _).trans (prob_le_one), ?_⟩
  intro x
  rcases le_total 0 x with h|h
  · exact (min_le_left _ _).trans (measure_mono (fun a ha => (lt_of_lt_of_le ha h).ne'))
  · exact (min_le_right _ _).trans (measure_mono (fun a ha => (lt_of_le_of_lt h ha).ne))

def changed (E : Set (Ω × State)) (e f : Key) : Set Trial :=
  {z | z.1 ∈ E ∧ z.1.1 e ≠ z.2 e ∧ z.1.1 f ≠ z.2 f}

private theorem chance {ω : Ω} {e f : Key} (hne : e ≠ f) {d : ℝ≥0∞}
    (hd : ∀ x : ℝ, d ≤ ν {a | x ≠ a}) :
    d * d ≤ μ ν {s | ω e ≠ s e ∧ ω f ≠ s f} := by
  let t (k : Key) := {a | ω k ≠ a}
  have he : {s : Ω | ω e ≠ s e ∧ ω f ≠ s f} =
      (({e,f} : Finset Key) : Set Key).pi t := by
    ext s
    simp [t]
  rw [he, μ, Measure.infinitePi_pi _ (t := t) (fun k _ =>
    (measurableSet_eq_fun measurable_const measurable_id).compl),
    Finset.prod_insert (by simp [hne]),Finset.prod_singleton]
  exact mul_le_mul' (hd (ω e)) (hd (ω f))

theorem fresh (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) {E : Set (Ω × State)} (he : MeasurableSet E)
    (hp : (ρ : Measure (Ω × State)) E ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ e f : Key, e ≠ f → c ≤ (draws ρ ν).real (changed E e f) := by
  obtain ⟨d,hd,_,h⟩ := spread hi hm hv
  let c := d * d * (ρ : Measure (Ω × State)) E
  have lower (e f : Key) (hne : e ≠ f) : c ≤ draws ρ ν (changed E e f) := by
    have hm (i : Key) : MeasurableSet {z : Trial | z.1.1 i ≠ z.2 i} :=
      (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst.fst)
        ((measurable_pi_apply i).comp measurable_snd)).compl
    have hc : MeasurableSet (changed E e f) :=
      (he.preimage measurable_fst).inter ((hm e).inter (hm f))
    unfold c draws
    rw [Measure.prod_apply hc, ← lintegral_indicator_one he, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ E
    · simpa only [Set.indicator_of_mem hx, Pi.one_apply,mul_one,changed, Set.preimage_ofPred_eq,
        hx,true_and] using chance (ω := x.1) hne h
    · simp [hx]
  have hc : c ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top _ _) (lower (0,1) (0,2) (by decide))
  exact ⟨c.toReal,ENNReal.toReal_pos (by unfold c; positivity) hc,
    fun e f hne => ENNReal.toReal_mono (measure_ne_top _ _) (lower e f hne)⟩

theorem no_escape {X : Type} [MeasurableSpace X] {m : Measure X} [IsProbabilityMeasure m]
    {x : X → ℝ} {y : ℕ → X → ℝ} (hx : Measurable x) (hy : ∀ n, Measurable (y n))
    (he : ∀ n, m {z | y n z = 0} = m {z | x z = 0})
    (ht : ∀ᵐ z ∂m, Tendsto (fun n => y n z) atTop (𝓝 (x z))) :
    Tendsto (fun n => m.real {z | x z = 0 ∧ y n z ≠ 0}) atTop (𝓝 0) := by
  let A := {z | x z = 0}
  let B (n : ℕ) := {z | y n z = 0}
  have ha : MeasurableSet A := measurableSet_eq_fun hx measurable_const
  have hb (n : ℕ) : MeasurableSet (B n) := measurableSet_eq_fun (hy n) measurable_const
  let f n := (B n \ A).indicator (fun _ => (1:ℝ))
  have hm (n) : Measurable (f n) := measurable_const.indicator ((hb n).inter ha.compl)
  have hbd (n) : ∀ᵐ z ∂m, ‖f n z‖ ≤ 1 := by
    exact ae_of_all _ fun z => by unfold f Set.indicator; split <;> simp
  have hlim : ∀ᵐ z ∂m, Tendsto (fun n => f n z) atTop (𝓝 0) := by
    filter_upwards [ht] with z hz
    apply tendsto_const_nhds.congr'
    by_cases h : x z = 0
    · exact Eventually.of_forall fun n => (Set.indicator_of_notMem
        (show z ∉ B n \ A from fun h' => h'.2 h) _).symm
    · filter_upwards [hz.eventually (isOpen_ne.mem_nhds h)] with n hn
      exact (Set.indicator_of_notMem (show z ∉ B n \ A from fun h' => hn h'.1) _).symm
  have hl : Tendsto (fun n => ∫ z, f n z ∂m) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hm n).aestronglyMeasurable) (integrable_const _) hbd hlim
  refine hl.congr fun n => ?_
  change (∫ z, (B n \ A).indicator (fun _ => (1:ℝ)) z ∂m) = m.real (A \ B n)
  refine (integral_indicator_one (μ := m) (show MeasurableSet (B n \ A) from (hb n).inter ha.compl)).trans ?_
  rw [measureReal_sdiff' ha, measureReal_sdiff' (hb n)]
  simp only [measureReal_def, B, A, he, Set.union_comm]

end
end FVGibbs.Metastate.Sites

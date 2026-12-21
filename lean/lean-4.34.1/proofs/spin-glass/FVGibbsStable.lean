module

public import FVGibbsRisk
@[expose] public section

/-!
# Local separation along good volumes

The failure event is agreement on all words along every one of a
countable family of volume filters. A finite change of disorder can
enlarge the error constant. Quantification over that constant restores
invariance and makes the zero-one law applicable.
-/

namespace FVGibbs
open MeasureTheory Filter FVExterior BoundaryGap SpinReweight Real
open InfiniteExterior (Ω)
open scoped Topology ENNReal
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {β σ : ℝ} {j : Selection} {R : Radii}

def masked (β σ : ℝ) (j : Selection) (R : Radii) (K : ℕ) (w : List ℤ) (n : ℕ) :=
  (good β σ j R K n).indicator (Local.test β σ j w n)

def Merging (β σ : ℝ) (j : Selection) (R : Radii) : Set Ω :=
  {ω | ∀ (K : ℕ) (w : List ℤ), Tendsto (fun n => masked β σ j R K w n ω) atTop (𝓝 0)}

theorem measurable_mask (β σ : ℝ) (j : Selection) (R : Radii) (K : ℕ) (w : List ℤ) (n : ℕ) :
    Measurable (masked β σ j R K w n) :=
  (Local.measurable_test _ _ _ _ _).indicator (good_measurable _ _ _ _ _ _)

theorem measurable_merging (β σ : ℝ) (j : Selection) (R : Radii) :
    MeasurableSet (Merging β σ j R) := by
  simp only [Merging, Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_tendsto (𝓝 0) (measurable_mask β σ j R _ _)

theorem stable (hj : Middle j) (hR : ∀ i t, t ≤ R i t) (ω : Ω) (e : Key) (a : ℝ)
    (h : ω ∈ Merging β σ j R) : Function.update ω e a ∈ Merging β σ j R := by
  intro K w
  obtain ⟨k,hk⟩ := good_update β σ hj hR ω e a K
  let r := BoundaryTail.shift β σ ω e a
  let f (n : ℕ) := (|A r * masked β σ j R k w n ω +
      B r * masked β σ j R k (e.1 :: e.2 :: w) n ω| +
      |B r * masked β σ j R k [e.1,e.2] n ω|) / (A r - |B r|)
  have ht : Tendsto f atTop (𝓝 0) := by
    have h₁ := (h k w).const_mul (A r)
    have h₂ := (h k (e.1 :: e.2 :: w)).const_mul (B r)
    have h₃ := (h k [e.1,e.2]).const_mul (B r)
    simpa only [mul_zero, add_zero, abs_zero, zero_div] using
      (((h₁.add h₂).abs).add h₃.abs).div_const (A r - |B r|)
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
  filter_upwards [eventually_atTop.mpr (exhaust hj e.1),
    eventually_atTop.mpr (exhaust hj e.2),hk] with n hi hu hn
  by_cases hg : Function.update ω e a ∈ good β σ j R K n
  · have he := field_update (L := size n) (e := e) hi.1 hu.2 σ ω a
    simp only [Function.comp_apply,f,masked,Set.indicator_of_mem hg,
      Set.indicator_of_mem (hn hg)]
    exact reweight he (BoundaryTail.energy_change hi hu β σ ω a) w
  · simp only [Function.comp_apply,masked,Set.indicator_of_notMem hg, abs_zero]
    exact div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (SpinReweight.positive _).le

theorem mask_bound (β σ : ℝ) (j : Selection) (R : Radii) (K : ℕ) (w : List ℤ) (n : ℕ) (ω : Ω) :
    |masked β σ j R K w n ω| ≤ 2 := by
  by_cases h : ω ∈ good β σ j R K n
  · rw [masked, Set.indicator_of_mem h, Local.test, delta]
    exact (abs_sub _ _).trans ((add_le_add (moment_abs _ _ _ _ _ _) (moment_abs _ _ _ _ _ _)).trans_eq
      (by norm_num))
  · rw [masked, Set.indicator_of_notMem h, abs_zero]
    norm_num

theorem origin_test (β σ : ℝ) (j : Selection) (n : ℕ) (ω : Ω) :
    Local.test β σ j [0] n ω = WeakUniqueness.contrast project β σ j n ω := by
  have hh (x : SpinChain.Spin (size n)) :
      bit (left j n) 0 x = SpinChain.sign x (j n) := by simp [bit,left]
  simp only [Local.test, delta, moment, SpinReweight.word, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, hh, WeakUniqueness.contrast, WeakUniqueness.originMag,
    ChainBoundary.mag, ChainBoundary.vec]

theorem nonmerging (hj : Middle j)
    (he : ∀ᶠ n in atTop, 2 ≤ ∫ ω, WeakUniqueness.contrast project β σ j n ω ^ 2 ∂μ ν)
    (hR : ∀ i t, t ≤ R i t) (hgood : ∀ n, (μ ν).real (good β σ j R 1 n)ᶜ ≤ 1/8) :
    ∀ᵐ ω ∂μ ν, ω ∉ Merging β σ j R := by
  let f := masked β σ j R 1 [0]
  have hm (n : ℕ) : Measurable (fun ω => f n ω ^ 2) :=
    (measurable_mask _ _ _ _ _ _ _).pow_const _
  have hf (n : ℕ) : ∀ᵐ ω ∂μ ν, ‖f n ω ^ 2‖ ≤ 4 := by
    refine ae_of_all _ fun ω => ?_
    rw [Real.norm_eq_abs, abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (mask_bound _ _ _ _ _ _ _ ω) 2).trans_eq (by norm_num)
  have hn : ¬ ∀ᵐ ω ∂μ ν, Tendsto (fun n => f n ω) atTop (𝓝 0) := by
    intro h
    have ht : Tendsto (fun n => ∫ ω, f n ω ^ 2 ∂μ ν) atTop (𝓝 (∫ _ : Ω, (0:ℝ) ∂μ ν)) := by
      refine tendsto_integral_of_dominated_convergence (F := fun n ω => f n ω ^ 2)
        (f := fun _ => 0) (fun _ => 4) (fun n => (hm n).aestronglyMeasurable)
        (integrable_const _) hf ?_
      filter_upwards [h] with ω hω
      simpa using hω.pow 2
    have hlt : ∀ᶠ n in atTop, (∫ ω, f n ω ^ 2 ∂μ ν) < 1 :=
      ht.eventually (gt_mem_nhds (by simp))
    obtain ⟨n,h₁,h₂⟩ := (he.and hlt).exists
    let B := (good β σ j R 1 n)ᶜ
    have hB : MeasurableSet B := (good_measurable _ _ _ _ _ _).compl
    have hA : Integrable (fun ω => WeakUniqueness.contrast project β σ j n ω ^ 2) (μ ν) := by
      have ht : Measurable (WeakUniqueness.contrast project β σ j n) :=
        (measurable_difference β σ (j n)).comp (measurable_project _ _ _)
      refine .of_bound (ht.pow_const _).aestronglyMeasurable 4 (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_difference β σ (j n) _) 2).trans_eq (by norm_num)
    have hi : Integrable (fun ω => f n ω ^ 2) (μ ν) :=
      .of_bound (hm n).aestronglyMeasurable 4 (hf n)
    have hg := (integrable_const (μ := μ ν) (4:ℝ)).indicator hB
    have hle := h₁.trans (integral_mono hA (hi.add hg) (by
      intro ω
      change WeakUniqueness.contrast project β σ j n ω ^ 2 ≤ f n ω ^ 2 + B.indicator _ ω
      by_cases hω : ω ∈ B
      · rw [Set.indicator_of_mem hω]
        have hh : |WeakUniqueness.contrast project β σ j n ω| ≤ 2 :=
          abs_difference β σ (j n) _
        nlinarith [sq_abs (WeakUniqueness.contrast project β σ j n ω), abs_nonneg
          (WeakUniqueness.contrast project β σ j n ω), sq_nonneg (f n ω)]
      · have h' : ω ∈ good β σ j R 1 n := not_not.mp hω
        simp only [Set.indicator_of_notMem hω, f, masked, Set.indicator_of_mem h',
          origin_test, add_zero, le_refl]))
    simp only [Pi.add_apply] at hle
    rw [integral_add hi hg, integral_indicator hB, setIntegral_const, smul_eq_mul] at hle
    have hc : (μ ν).real B ≤ 1/8 := hgood n
    linarith
  have hz : μ ν (Merging β σ j R) = 0 :=
    TailInvariant.null (fun _ : Key => ν) (measurable_merging β σ j R)
      (TailInvariant.stable_of_update (stable hj hR)) (fun _ h => h 1 [0]) hn
  rw [ae_iff]
  simpa only [not_not, Set.ofPred_mem_eq] using hz

end
end FVGibbs

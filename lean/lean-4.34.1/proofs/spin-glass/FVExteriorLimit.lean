module

public import FiniteVariance
@[expose] public section

/-!
# Vanishing negative overlap under a fixed plus exterior

For a fixed positive inverse temperature and an arbitrary deterministic
choice of the left endpoint at each length, the negative overlap tends
to zero in mean. At sufficiently low temperature the averaged squared
single-site magnetization is eventually at least three quarters.
-/

namespace FVExterior
open MeasureTheory Filter SpinChain ChainBoundary FiniteField Real
open scoped Topology
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {L : ℕ} {σ β τ C : ℝ}

private theorem limit_distance_bounds {u : ℝ} (hL : 0 < L) (hσ : 0 < σ) (hu : σ ≤ u)
    (hb : 0 < β) (e : Edge L) :
    β * (4:ℝ)^(-σ) * (L:ℝ)^(-u) ≤ β * weight σ ⌈(L:ℝ)^(u/σ)⌉₊ e ∧
    β * weight σ ⌈(L:ℝ)^(u/σ)⌉₊ e ≤ β * (L:ℝ)^(-u) := by
  let r := (L:ℝ)^(u/σ)
  let R := ⌈r⌉₊
  let d := L - e.1.val + (R + e.2.val)
  have hp : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have h₁ : (L:ℝ) ≤ r := by
    simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_le hp ((one_le_div hσ).mpr hu)
  have h₂ : r ≤ (d:ℝ) :=
    (Nat.le_ceil r).trans (by exact_mod_cast (show R ≤ d by unfold d; omega))
  have h₃ : (d:ℝ) ≤ 4*r := by
    have h₄ : (d:ℝ) ≤ (L:ℝ) + (R:ℝ) + (L:ℝ) := by
      exact_mod_cast (show d ≤ L + R + L by unfold d; omega)
    have h₅ : (R:ℝ) < r + 1 := Nat.ceil_lt_add_one (by unfold r; positivity)
    linarith
  have he : (L:ℝ)^(-u) = r^(-σ) := by
    unfold r
    rw [← rpow_mul (Nat.cast_nonneg L),
      show (u/σ) * -σ = -u by field_simp]
  rw [he, mul_assoc, ← mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by linarith : 0 ≤ r)]
  exact ⟨mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by linarith) h₃ (by linarith)) hb.le,
    mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by linarith) h₂ (by linarith)) hb.le⟩

private theorem limit_scale {u : ℝ} (hu : u < 1) (hl : 2 < 3*u)
    (hb : 0 < β) (ht : 0 < τ) (σ C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L : ℕ in atTop,
      Scales.D (τ * (β * (4:ℝ)^(-σ) * (L:ℝ)^(-u)) * (L:ℝ)) +
        C * ((L:ℝ) * L) * (β * (L:ℝ)^(-u))^3 < ε := by
  have h₁ : Tendsto (fun L : ℕ => τ * (β * (4:ℝ)^(-σ)) * (L:ℝ)^(1-u)) atTop atTop :=
    ((tendsto_rpow_atTop (sub_pos.mpr hu)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity)
  have h₂ : Tendsto (fun L : ℕ => C * β^3 * (L:ℝ)^(-(3*u-2))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hl)).comp tendsto_natCast_atTop_atTop).const_mul
        (C * β^3)
  have ht := tendsto_log_atTop.comp h₁
  have hd := ((tendsto_const_nhds (x := (25:ℝ))).div_atTop (tendsto_sqrt_atTop.comp ht))
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop 32),
    hd.eventually (gt_mem_nhds (half_pos he)),h₂.eventually (gt_mem_nhds (half_pos he))]
    with L hL hlarge hD hsmall
  have hp : (0:ℝ) < L := by positivity
  have he : τ * (β * (4:ℝ)^(-σ) * (L:ℝ)^(-u)) * (L:ℝ) =
      τ * (β * (4:ℝ)^(-σ)) * (L:ℝ)^(1-u) := by
    rw [sub_eq_add_neg, rpow_add hp, rpow_one]
    ring
  have hf : C * ((L:ℝ) * L) * (β * (L:ℝ)^(-u))^3 =
      C * β^3 * (L:ℝ)^(-(3*u-2)) := by
    rw [show -(3*u-2) = 1 + 1 + -u + -u + -u by ring]
    simp only [rpow_add hp, rpow_one]
    ring
  rw [he, hf]
  exact lt_of_lt_of_eq (add_lt_add ((Scales.D_tail hlarge).trans_lt hD) hsmall) (add_halves ε)

theorem negative_limit (z : ℕ → ℤ) (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hσ : 1/2 < σ) (hu : σ < 1) (hb : 0 < β) :
    Tendsto (fun L => ∫ ω, test β σ 1 qneg (project L (z L) σ ω) ∂μ ν) atTop (𝓝 0) := by
  obtain ⟨τ,C,ht,_,hcross⟩ := FVCompare.crossing hi hm hv
  let u := (1+σ)/2
  have hl : 2 < 3*u := by unfold u; linarith
  have hu' : u < 1 := by unfold u; linarith
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [eventually_gt_atTop 0, limit_scale hu' hl hb ht σ C he] with L hL h
  have ha : 0 ≤ ∫ ω, test β σ 1 qneg (project L (z L) σ ω) ∂μ ν := by
    refine integral_nonneg fun ω => Finset.sum_nonneg fun w _ => ?_
    exact mul_nonneg (Covariance.base_nonneg (law_nonneg β σ 1 _) (law_nonneg β σ 1 _) w)
      (le_max_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ha]
  exact lt_of_le_of_lt (window_estimate (z L) hσ hm hv hcross hL ⌈(L:ℝ)^(u/σ)⌉₊ (by positivity)
    (limit_distance_bounds hL (by linarith : 0 < σ) (by unfold u; linarith) hb)) h

open InfiniteExterior (Ω naturalCut)

private def translate (z : ℤ) (ω : Ω) (e : Key) := ω (z+e.1, z+e.2)

private theorem translate_preserving (ν : Measure ℝ) [IsProbabilityMeasure ν] (z : ℤ) :
    MeasurePreserving (translate z) (μ ν) (μ ν) := by
  have hi : Function.Injective (fun e : Key => (z+e.1,z+e.2)) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simpa using h
  exact ⟨by unfold translate; fun_prop, Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Key => ν) hi⟩

private theorem translated (L : ℕ) (z : ℤ) (σ : ℝ) (ω : Ω) :
    project L 0 σ (translate z ω) = project L z σ ω := by
  have h (i : Fin L) (n : ℕ) :
      naturalCut 0 σ i n (translate z ω) = naturalCut z σ i n ω := by
    simp only [naturalCut, translate, zero_add, ← add_assoc, ← add_sub_assoc, add_zero]
  simp only [project, field, h, translate, zero_add]

/-- Uniform in the translate of the interval. For fixed β, the length
threshold is allowed to depend on β. -/
theorem magnetization_large (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hσ : 1/2 < σ) (hu : σ < 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ β ≥ B, ∀ᶠ L : ℕ in atTop, ∀ z : ℤ,
      3/4 ≤ ∫ ω, (∑ i : Fin L, mag β σ 1 i (project L z σ ω) ^ 2) / (L:ℝ) ∂μ ν := by
  obtain ⟨τ,C,ht,_,hcross⟩ := FVCompare.crossing hi hm hv
  obtain ⟨B,hB,N,h⟩ := FVOrder.finite_order hi hm hv hσ hu (show (0:ℝ) < 1/8 by norm_num)
  refine ⟨B,hB,?_⟩
  intro β hβ
  have hl : Large ν σ β := ⟨N, fun L hn hl => h β hβ L hn hl false⟩
  have hb : 0 < β := zero_lt_one.trans_le (hB.trans hβ)
  filter_upwards [signed_large 0 hσ hu hm hv hb ht hcross hl] with L hL
  intro z
  have hsite (d : Draw L) (i : Fin L) :
      (∑ z : Spin L × Spin L,
        Covariance.base (law β σ 1 d) (law β σ 1 d) z * site z i) = mag β σ 1 i d ^ 2 := by
    rw [Fintype.sum_prod_type, sq]
    exact Covariance.rep_mul _ (fun x => vec x i) (fun x => vec x i)
  have h (d : Draw L) :
      test β σ 1 overlap d = (∑ i, mag β σ 1 i d ^ 2) / (L : ℝ) := by
    unfold test pair Covariance.mean
    simp only [overlap_fin, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [hsite]
  have hme := (integrable_test (m := μ ν) (measurable_project L 0 σ) β σ overlap).aestronglyMeasurable
  have hpres := translate_preserving ν z
  have hme' : AEStronglyMeasurable (fun ω => test β σ 1 overlap (project L 0 σ ω))
      ((μ ν).map (translate z)) := by rw [hpres.map_eq]; exact hme
  have hh := integral_map hpres.measurable.aemeasurable hme'
  rw [hpres.map_eq] at hh
  exact hL.trans_eq (hh.trans (integral_congr_ae
    (ae_of_all _ (fun ω => by dsimp only; rw [translated,h]))))

end
end FVExterior

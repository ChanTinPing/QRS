module

public import FVGibbsLimit
public import FVGibbsFlowSpec
public import Mathlib.MeasureTheory.Measure.Portmanteau
@[expose] public section

/-!
# Distance-ordered fields on a good weak limit

The tail event is open in the full configuration space, so every
uniform bound along the approximating subsequence passes to the weak
limit. The resulting field series is almost surely Cauchy at all sites.
-/

namespace FVGibbs
open MeasureTheory Filter FVExterior BoundaryGap Real
open InfiniteExterior (Ω)
open scoped Topology ENNReal
noncomputable section

variable {β σ : ℝ} {ω : Ω} {p : State} {j : Selection}

theorem continuous_toggle (i : ℤ) : Continuous (toggle i) :=
  (continuous_update i).comp (continuous_id.prodMk
    ((continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply i)))

theorem measurable_field_sum (β σ : ℝ) (ω : Ω) (i : ℤ) :
    Measurable (localField β σ ω i) :=
  Measurable.limsup fun _ => (continuous_trunc _ _ _ _ _).measurable

theorem measurable_c (β σ : ℝ) (ω : Ω) (i : ℤ) : Measurable (c β σ ω i) := by
  unfold c
  exact measurable_const.div (measurable_const.add
    (((measurable_const.mul (continuous_spin i).measurable).mul
      (measurable_field_sum β σ ω i)).exp))

theorem c_pos (β σ : ℝ) (ω : Ω) (i : ℤ) (s : Config) : 0 < c β σ ω i s := by
  unfold c
  positivity

theorem c_le_one (β σ : ℝ) (ω : Ω) (i : ℤ) (s : Config) : c β σ ω i s ≤ 1 :=
  by
    unfold c
    rw [div_le_iff₀ (by positivity), one_mul]
    exact le_add_of_nonneg_right (exp_pos _).le

theorem risk_limit {pₙ : ℕ → State} (hp : Tendsto pₙ atTop (𝓝 p)) (β σ : ℝ) (ω : Ω)
    (i : ℤ) (r : ℕ) (ε : ℝ) {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ᶠ n in atTop, (pₙ n : Measure Config).real (bad β σ ω i r ε) ≤ δ) :
    (p : Measure Config).real (bad β σ ω i r ε) ≤ δ := by
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hd).mp
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hp
    (isOpen_bad β σ ω i r ε)).trans ?_
  exact (liminf_le_limsup).trans (limsup_le_of_le (by isBoundedDefault)
    (h.mono fun n hn => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hd).mpr hn))

theorem fields_limit (hg : IsGoodLimit β σ j ω p) : Fields β σ ω p := by
  obtain ⟨u,_,ht,hr⟩ := hg
  apply ae_all_iff.mpr
  intro i
  have h (t : ℕ) : ∀ᵐ s ∂(p : Measure Config), ∃ r, s ∉ bad β σ ω i r (tol t) := by
    rw [ae_iff]
    simp only [not_exists, not_not]
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    refine le_antisymm (le_of_forall_pos_le_add ?_) ENNReal.toReal_nonneg
    intro δ hd
    obtain ⟨r,_,hh⟩ := hr i (tol t) δ (tol_pos t) hd 0
    rw [zero_add]
    refine (measureReal_mono (show {s | ∀ m, s ∈ bad β σ ω i m (tol t)} ⊆
      bad β σ ω i r (tol t) from fun _ hs => hs r) (measure_ne_top _ _)).trans ?_
    exact risk_limit ht β σ ω i r _ hd.le hh
  filter_upwards [ae_all_iff.mpr h] with s hs
  have hc : CauchySeq (fun r => trunc β σ ω i r s) := by
    refine Metric.cauchySeq_iff'.mpr fun ε he => ?_
    obtain ⟨t,ht⟩ := exists_nat_one_div_lt he
    obtain ⟨r,hn⟩ := hs t
    refine ⟨r,fun m hm => ?_⟩
    rcases hm.eq_or_lt with heq|hlt
    · simpa only [heq,dist_self] using he
    · rw [Real.dist_eq]
      exact lt_of_le_of_lt (not_lt.mp (fun h' => hn ⟨m,hlt,h'⟩)) ht
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  unfold localField
  rwa [hx.limsup_eq]

theorem approx_field {s : Config} {i : ℤ} {r : ℕ} {ε : ℝ} (h : s ∉ bad β σ ω i r ε) :
    |localField β σ ω i s - trunc β σ ω i r s| ≤ ε := by
  have hh : ∀ᶠ m in atTop, |trunc β σ ω i m s - trunc β σ ω i r s| ≤ ε :=
    (eventually_gt_atTop r).mono fun m hm => not_lt.mp (fun ht => h ⟨m,hm,ht⟩)
  have hi : ∀ᶠ m in atTop, trunc β σ ω i m s ≤ trunc β σ ω i r s + ε :=
    hh.mono fun _ h' => by linarith [(abs_le.mp h').2]
  have hl : ∀ᶠ m in atTop, trunc β σ ω i r s - ε ≤ trunc β σ ω i m s :=
    hh.mono fun _ h' => by linarith [(abs_le.mp h').1]
  have hu := limsup_le_of_le (isBoundedUnder_of_eventually_ge hl).isCoboundedUnder_le hi
  have hd := le_limsup_of_frequently_le hl.frequently (isBoundedUnder_of_eventually_le hi)
  unfold localField
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end
end FVGibbs

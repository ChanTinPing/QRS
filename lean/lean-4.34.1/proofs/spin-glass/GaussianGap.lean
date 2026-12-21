module

public import BoundaryGap
public import ExteriorSeries
public import QuantitativeChain
@[expose] public section

/-!
# Mean squared magnetization on the original infinite Gaussian array

Every interval uses the same underlying couplings. The exterior vector
is the limit of the two-sided distance sums. Its law is transferred
only for the chosen volume when computing the averaged observables.
-/

namespace GaussianGap
open MeasureTheory Real SpinChain FiniteField ChainBoundary BoundaryGap InfiniteExterior
noncomputable section

variable {L : ℕ} {σ β : ℝ}

/-- The direct disorder average over an interval starting at z. -/
def observe (β σ : ℝ) (z : ℤ) (f : Spin L × Spin L → ℝ) :=
  ∫ ω, test β σ 1 f (project L z σ ω) ∂μ

def meanSquare (β σ : ℝ) (L : ℕ) (z : ℤ) :=
  (∑ i : Fin L, ∫ ω, mag β σ 1 i (project L z σ ω)^2 ∂μ) / (L:ℝ)

private theorem transfer_draw (hσ : 1/2 < σ) (z : ℤ) {f : Draw L → ℝ}
    (hm : Measurable f) :
    (∫ ω, f (project L z σ ω) ∂μ) = ∫ d, f (scale σ d) ∂disorder L := by
  have hh : μ.map (project L z σ) = marginal L σ := project_law L z hσ
  rw [← integral_map (measurable_project _ _ _).aemeasurable hm.aestronglyMeasurable,
    hh, ← (scaled L σ).map_eq, integral_map (scaled L σ).measurable.aemeasurable
    hm.aestronglyMeasurable]

private theorem law_scale (β σ : ℝ) (d : Draw L) :
    law β σ 1 (scale σ d) = law β σ (sd σ) d := by
  have he (x : Spin L) : charge 1 (scale σ d).2 x = charge (sd σ) d.2 x := by
    simp only [charge, scale, Pi.one_apply, one_mul]
  simp only [law, he]
  rfl

theorem observe_eq (hσ : 1/2 < σ) (β : ℝ) (z : ℤ) (f : Spin L × Spin L → ℝ) :
    observe β σ z f = ∫ d, test β σ (sd σ) f d ∂disorder L := by
  have hm : Measurable (test β σ (1 : Fin L → ℝ) f) := by
    unfold test pair Covariance.mean Covariance.base law Covariance.law Covariance.norm
      Covariance.ray charge energy
    fun_prop
  rw [observe, transfer_draw hσ z hm]
  simp only [test, law_scale]

theorem meanSquare_eq (hσ : 1/2 < σ) (β : ℝ) (L : ℕ) (z : ℤ) :
    meanSquare β σ L z = (∑ i : Fin L, square β σ (sd σ) i) / (L:ℝ) := by
  unfold meanSquare
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : Measurable (fun d => mag β σ 1 i d ^ 2) := by
    unfold mag Covariance.mean law Covariance.law Covariance.norm Covariance.ray charge energy
    fun_prop
  rw [transfer_draw hσ z hm]
  simp only [square, mag, law_scale]

theorem magnetic_identity (hσ : 1/2 < σ) (β : ℝ) (L : ℕ) (z : ℤ) :
    meanSquare β σ L z = observe β σ z (overlap (L := L)) := by
  rw [meanSquare_eq hσ, observe_eq hσ, ChainBoundary.magnetic_identity]

private theorem floor_le (hσ : 1/2 < σ) (i : Fin L) :
    floorSD σ L ^ 2 ≤ sd σ i ^ 2 := by
  rw [sd, sq_sqrt (ChainExterior.var_nonneg _ _)]
  exact ChainExterior.var_floor hσ i

theorem negative (hσ : 1/2 < σ) (hb : 0 < β) (hl : 0 < L) (z : ℤ) :
    observe β σ z (qneg (L := L)) ≤ Scales.D (β * (2:ℝ)^(-σ) * (L:ℝ)^(1-σ)) := by
  have he : fieldSize β σ L = β * (2:ℝ)^(-σ) * (L:ℝ)^(1-σ) := by
    rw [fieldSize, floorSD, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
      (by positivity : (0 : ℝ) ≤ L), sub_eq_add_neg,
      rpow_add (by positivity : (0 : ℝ) < L), rpow_one]
    linear_combination β * (2 : ℝ)^(-σ) * (L : ℝ)^(-σ) *
      (sq_sqrt (by positivity : (0 : ℝ) ≤ L))
  rw [observe_eq hσ, ← he]
  exact neg_bound LocalField.positive hb hl (floor_le hσ)

theorem all_lengths (hσ : 1/2 < σ) (hu : σ < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ β ≥ B, ∀ L : ℕ, 0 < L → ∀ z : ℤ,
      3/4 ≤ meanSquare β σ L z := by
  obtain ⟨b,h⟩ := ChainBoundary.average LocalField.positive (by linarith : 0 ≤ σ) hu
  refine ⟨max 1 b, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro β hβ L hl z
  rw [meanSquare_eq hσ]
  exact h β ((le_max_right _ _).trans hβ) L hl _ (floor_le hσ)


theorem absolute (hσ : 1/2 < σ) (hu : σ < 1) (hb : 0 < β) (hl : 0 < L) (z : ℤ) :
    1 - observe β σ z (fun w : Spin L × Spin L => |overlap w|) ≤
      QuantitativeChain.series β σ := by
  let p := fun (h : Fin L → ℝ) (x : Spin L) => exp (β * charge (sd σ) h x)
  have hm (x : Spin L) : Measurable (fun h => p h x) := by unfold p charge; fun_prop
  have hv (h : Fin L → ℝ) : (∀ x, 0 ≤ p h x) ∧ ∑ x, p h x ≠ 0 :=
    ⟨fun _ => (exp_pos _).le, (Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty).ne'⟩
  have hh := (QuantitativeChain.independent hb (by linarith : 0 ≤ σ) hu hl false
    (std (Fin L)) p hm (ae_of_all _ hv)).1
  rw [observe_eq hσ, disorder, integral_prod_symm _ (integral_test β σ (sd σ) _)]
  simp only [expect_energy] at hh
  exact hh

private theorem signed (hσ : 1/2 < σ) (β : ℝ) (L : ℕ) (z : ℤ) :
    observe β σ z (overlap (L := L)) =
      observe β σ z (fun w : Spin L × Spin L => |overlap w|) -
        2 * observe β σ z (qneg (L := L)) := by
  have he (d : Draw L) :
      test β σ (sd σ) overlap d = test β σ (sd σ) (fun w => |overlap w|) d -
        2 * test β σ (sd σ) qneg d := by
    have hid (w : Spin L × Spin L) : overlap w = |overlap w| - 2 * qneg w := by
      rcases le_total 0 (overlap w) with h|h
      · rw [qneg, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]; ring
      · rw [qneg, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]; ring
    unfold test pair Covariance.mean
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    exact (congrArg (fun t => Covariance.base (law β σ (sd σ) d) (law β σ (sd σ) d) w * t)
      (hid w)).trans (by ring)
  simp only [observe_eq hσ, he]
  rw [integral_sub (integral_test β σ (sd σ) _) ((integral_test β σ (sd σ) qneg).const_mul 2),
    integral_const_mul]

/-- The displayed magnetic inequality, with the exact series and field
strength. The interval may have any positive length and any location. -/
theorem quantitative (hσ : 1/2 < σ) (hu : σ < 1) (hb : 0 < β) (hl : 0 < L) (z : ℤ) :
    1 - QuantitativeChain.series β σ - 2 * Scales.D (β * (2:ℝ)^(-σ) * (L:ℝ)^(1-σ))
      ≤ meanSquare β σ L z := by
  rw [magnetic_identity hσ, signed hσ]
  exact sub_le_sub (sub_le_comm.mp (absolute hσ hu hb hl z))
    (mul_le_mul_of_nonneg_left (negative hσ hb hl z) (by norm_num))

open Filter
open scoped Topology

/-- The lower bound itself tends to one uniformly in length.
In particular its value is at least 3/4 for ε = 1/4. -/
theorem uniform (hσ : 1/2 < σ) (hu : σ < 1) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ β ≥ B, ∀ L : ℕ, 0 < L → ∀ z : ℤ,
      1 - ε ≤ 1 - QuantitativeChain.series β σ -
        2 * Scales.D (β * (2:ℝ)^(-σ) * (L:ℝ)^(1-σ)) ∧
      1 - QuantitativeChain.series β σ - 2 * Scales.D (β * (2:ℝ)^(-σ) * (L:ℝ)^(1-σ))
        ≤ meanSquare β σ L z := by
  have hd : 0 < QuantitativeChain.delta σ := by unfold QuantitativeChain.delta; linarith
  have hr : 0 < QuantitativeChain.ratio σ := by
    unfold QuantitativeChain.ratio QuantitativeChain.delta; linarith
  have hr' : QuantitativeChain.ratio σ < 1 := by unfold QuantitativeChain.ratio; linarith
  have hs : Tendsto (fun b => QuantitativeChain.series b σ) atTop (𝓝 0) :=
    Scales.series_tendsto hd hr hr'
  have ht : Tendsto (fun b : ℝ => log (b * (2:ℝ)^(-σ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.atTop_mul_const (by positivity))
  obtain ⟨B,hB⟩ := eventually_atTop.mp ((hs.eventually (gt_mem_nhds (half_pos he))).and
    (ht.eventually (eventually_ge_atTop (max 32 ((100/ε)^2)))))
  refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro b h L hl z
  have hb : 0 < b := zero_lt_one.trans_le ((le_max_left _ _).trans h)
  obtain ⟨hsmall,hh⟩ := hB b ((le_max_right _ _).trans h)
  have hL : (1:ℝ) ≤ (L:ℝ) := by exact_mod_cast hl
  let v := b * (2:ℝ)^(-σ) * (L:ℝ)^(1-σ)
  have hv : max 32 ((100/ε)^2) ≤ log v :=
    hh.trans (log_le_log (by positivity) (le_mul_of_one_le_right (by positivity)
      (one_le_rpow hL (by linarith))))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hv
  have hroot := le_sqrt_of_sq_le h₂
  have h₃ : Scales.D v ≤ ε/4 := by
    refine (Scales.D_tail h₁).trans ?_
    rw [div_le_iff₀ (sqrt_pos_of_pos (by linarith : 0 < log v))]
    linarith [(div_le_iff₀ he).mp hroot]
  refine ⟨?_,quantitative hσ hu hb hl z⟩
  change 1 - ε ≤ 1 - QuantitativeChain.series b σ - 2 * Scales.D v
  linarith

end
end GaussianGap

module

public import FVGibbsFields
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
@[expose] public section

/-!
# Exact single-spin transport

The reversible finite measure c dp is determined by its integrals on
continuous functions. Its invariance extends balance to measurable tests
without any exponential moment assumption. Reversal also preserves
fields and balance.
-/

namespace FVGibbs
open MeasureTheory Filter Real
open InfiniteExterior (Ω)
open scoped Topology ENNReal
noncomputable section

variable {β σ : ℝ} {ω : Ω} {p : State} {i : ℤ}

theorem Balance.meas (h : Balance β σ ω p i) {f : Config → ℝ} (hf : Measurable f) :
    (∫ s, f s * c β σ ω i s ∂(p : Measure Config)) =
      ∫ s, f (toggle i s) * c β σ ω i s ∂(p : Measure Config) := by
  let d (s : Config) := ENNReal.ofReal (c β σ ω i s)
  let ν := (p : Measure Config).withDensity d
  have hd : Measurable d := (measurable_c β σ ω i).ennreal_ofReal
  have hν : ν ≤ (p : Measure Config) := by
    have hh : ν ≤ (p : Measure Config).withDensity (fun _ => 1) :=
      withDensity_mono (ae_of_all _ fun s =>
        ENNReal.ofReal_le_one.mpr (c_le_one β σ ω i s))
    simpa using hh
  let : IsFiniteMeasure ν := isFiniteMeasure_of_le _ hν
  have eq (g : Config → ℝ) : (∫ s, g s ∂ν) = ∫ s, g s * c β σ ω i s ∂(p : Measure Config) := by
    unfold ν
    rw [integral_withDensity_eq_integral_toReal_smul hd
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun s => by
      simp only [d, ENNReal.toReal_ofReal (c_pos _ _ _ _ _).le, smul_eq_mul, mul_comm])
  have ht := (continuous_toggle i).measurable
  have hm : ν.map (toggle i) = ν := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro g
    have hg : Continuous (fun x => g x) := g.continuous
    rw [integral_map ht.aemeasurable hg.aestronglyMeasurable, eq, eq]
    exact (h g g.continuous).symm
  rw [← eq, ← eq (fun s => f (toggle i s)),
    ← integral_map ht.aemeasurable hf.aestronglyMeasurable, hm]

private theorem trunc_turn (β σ : ℝ) (ω : Ω) (i : ℤ) (r : ℕ) (s : Config) :
    trunc β σ ω i r (turn s) = -trunc β σ ω i r s := by
  have hs (j : ℤ) : spin (turn s) j = -spin s j := by unfold spin turn; cases s j <;> simp
  simp only [trunc, hs, mul_neg, ← neg_add, Finset.sum_neg_distrib]

private theorem turn_converges {s : Config}
    (h : Tendsto (fun r => trunc β σ ω i r s) atTop (𝓝 (localField β σ ω i s))) :
    Tendsto (fun r => trunc β σ ω i r (turn s)) atTop (𝓝 (-localField β σ ω i s)) := by
  simp only [trunc_turn]
  exact h.neg

theorem Fields.turn (h : Fields β σ ω p) : Fields β σ ω (reverse p) := by
  unfold Fields reverse
  rw [ProbabilityMeasure.toMeasure_map, ae_all_iff]
  intro j
  rw [ae_map_iff continuous_turn.measurable.aemeasurable
    (measurableSet_tendsto_fun (fun r => (continuous_trunc β σ ω j r).measurable)
      (measurable_field_sum β σ ω j))]
  filter_upwards [h] with s hs
  have ht := turn_converges (hs j)
  exact (show localField β σ ω j (FVGibbs.turn s) = -localField β σ ω j s from
    ht.limsup_eq).symm ▸ ht

theorem Balance.turn (h : Balance β σ ω p i) (hF : Fields β σ ω p) :
    Balance β σ ω (reverse p) i := by
  intro f hf
  have comm (s : Config) : toggle i (FVGibbs.turn s) = FVGibbs.turn (toggle i s) := by
    ext j
    by_cases hj : j = i
    · subst j; simp [toggle, FVGibbs.turn]
    · simp [toggle, FVGibbs.turn, hj]
  have hc : ∀ᵐ s ∂(p : Measure Config), c β σ ω i (FVGibbs.turn s) = c β σ ω i s := by
    filter_upwards [hF] with s hs
    have hspin : spin (FVGibbs.turn s) i = -spin s i := by
      unfold spin FVGibbs.turn; cases s i <;> simp
    have ht : localField β σ ω i (FVGibbs.turn s) = -localField β σ ω i s :=
      (turn_converges (hs i)).limsup_eq
    rw [c, c, ht, hspin, mul_neg 2, neg_mul_neg]
  have hl : Measurable (fun s => f s * c β σ ω i s) :=
    hf.measurable.mul (measurable_c β σ ω i)
  have hr : Measurable (fun s => f (toggle i s) * c β σ ω i s) :=
    (hf.comp (continuous_toggle i)).measurable.mul (measurable_c β σ ω i)
  rw [reverse, ProbabilityMeasure.toMeasure_map, integral_map
    continuous_turn.measurable.aemeasurable hl.aestronglyMeasurable, integral_map
    continuous_turn.measurable.aemeasurable hr.aestronglyMeasurable]
  refine Eq.trans ?_ ((h _ (hf.comp continuous_turn)).trans ?_)
  · exact integral_congr_ae (hc.mono fun s hs => by simp [hs])
  · exact integral_congr_ae (hc.mono fun s hs => by simp [comm, hs])

end
end FVGibbs

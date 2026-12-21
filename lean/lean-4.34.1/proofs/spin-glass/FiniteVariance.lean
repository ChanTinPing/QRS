module

public import FVOrder
public import FVChaos
@[expose] public section

/-!
# The finite-variance theorem, including the infinite chain

We take the infimum over actual values. The extra probability space for
the nonnegative weights is arbitrary, with the internal product law
inside the expectation. Its universe can be fixed at any level.
-/

namespace FVOrder
open MeasureTheory FiniteField SpinChain Filter
open scoped Topology
noncomputable section
universe u

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {L : ℕ}
    {σ β ε : ℝ} {per : Bool}

theorem measurable_square (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (per : Bool) (β σ : ℝ) {Ω : Type*} [MeasurableSpace Ω] {p : Ω → Spin L → ℝ}
    (hp : ∀ x, Measurable (fun ω => p ω x)) :
    Measurable (fun ω => square ν per β σ (p ω)) := by
  let g (d : Ω × (Edge L → ℝ)) := pair (Covariance.law (p d.1) (energy per σ d.2) β)
    (fun z => overlap z ^ 2)
  have h : Measurable g := by
    have hp' (x : Spin L) : Measurable (fun d : Ω × (Edge L → ℝ) => p d.1 x) :=
      (hp x).comp measurable_fst
    unfold g pair Covariance.mean Covariance.base Covariance.law Covariance.norm Covariance.ray energy
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν := Measure.pi (fun _ : Edge L => ν))).measurable

def values (ν : Measure ℝ) (per : Bool) (σ β : ℝ) (L : ℕ) : Set ℝ :=
  {v | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (κ : Measure Ω) (_ : IsProbabilityMeasure κ)
      (p : Ω → Spin L → ℝ), (∀ x, Measurable (fun ω => p ω x)) ∧
      (∀ᵐ ω ∂κ, (∀ x, 0 ≤ p ω x) ∧ ∑ x, p ω x ≠ 0) ∧
      v = ∫ ω, square ν per β σ (p ω) ∂κ}

theorem nonempty_values (ν : Measure ℝ) (per : Bool) (σ β : ℝ) (L : ℕ) :
    (values.{u} ν per σ β L).Nonempty := by
  let Ω := PUnit.{u+1}
  let : MeasurableSpace Ω := ⊤
  refine ⟨_, Ω, inferInstance, Measure.dirac PUnit.unit, inferInstance,
    fun _ _ => 1, fun _ => measurable_const, ae_of_all _ (fun _ => ⟨fun _ => zero_le_one, ?_⟩), rfl⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact_mod_cast Fintype.card_ne_zero

theorem independent (hL : 0 < L)
    (h : ∀ p : Spin L → ℝ, (∀ x, 0 ≤ p x) → (∑ x, p x ≠ 0) → 1 - square ν per β σ p ≤ ε) :
    ∀ v ∈ values.{u} ν per σ β L, 1 - ε ≤ v ∧ v ≤ 1 := by
  rintro v ⟨Ω,m,κ,hκ,p,hp,hv,rfl⟩
  have hb := hv.mono fun ω hω => bounds ν per β σ hL hω.1 hω.2
  have hi : Integrable (fun ω => square ν per β σ (p ω)) κ :=
    .of_bound (measurable_square ν per β σ hp).aestronglyMeasurable 1 (by
      filter_upwards [hb] with ω hω
      simpa only [Real.norm_eq_abs,abs_of_nonneg hω.1] using hω.2)
  have ha := integral_mono_ae (integrable_const (1 - ε)) hi (hv.mono fun ω hh =>
    sub_le_comm.mp (h (p ω) hh.1 hh.2))
  have hc := integral_mono_ae hi (integrable_const (1:ℝ)) (hb.mono fun _ hh => hh.2)
  simp only [integral_const, probReal_univ, one_smul] at ha hc
  exact ⟨ha,hc⟩

theorem infimum_close (hL : 0 < L) (he : 0 < ε)
    (h : ∀ p : Spin L → ℝ, (∀ x, 0 ≤ p x) → (∑ x, p x ≠ 0) → 1 - square ν per β σ p ≤ ε/2) :
    dist (sInf (values.{u} ν per σ β L)) 1 < ε := by
  let S := values.{u} ν per σ β L
  have hb := independent.{u} hL h
  have ha : 1 - ε/2 ∈ lowerBounds S := fun _ hx => (hb _ hx).1
  have hn : S.Nonempty := nonempty_values _ _ _ _ _
  have hl : 1 - ε/2 ≤ sInf S := le_csInf hn ha
  obtain ⟨x,hx⟩ := hn
  have hu : sInf S ≤ 1 := (csInf_le ⟨_,ha⟩ hx).trans (hb _ hx).2
  change dist (sInf S) 1 < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem separation (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hs : 1/2 < σ) (hu : σ < 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ β ≥ B, FVExterior.Separation ν σ β := by
  obtain ⟨τ,C,hτ,hC,hcross⟩ := FVCompare.crossing hi hm hv
  obtain ⟨B,hB,N,h⟩ := finite_order hi hm hv hs hu (show (0:ℝ) < 1/8 by norm_num)
  refine ⟨B,hB,?_⟩
  intro β hβ
  exact FVExterior.weak_uniqueness hi hm hv hs hu (zero_lt_one.trans_le (hB.trans hβ))
    hτ hC hcross ⟨N, fun L hn hl => h β hβ L hn hl false⟩

/-- Theorem 4. The joint filter lets length and inverse temperature grow
at arbitrary relative speeds. For atomless disorder the second conclusion
is uniform even in the shortest positive lengths. The final conclusion
uses one infinite array of couplings for both exterior signs. -/
theorem theorem_four (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0)
    (hv : 0 < ∫ x, x^2 ∂ν) (hs : 1/2 < σ) (hu : σ < 1) :
    (∀ per : Bool, Tendsto (fun b : ℝ × ℕ => sInf (values.{u} ν per σ b.1 b.2))
      atTop (𝓝 1)) ∧
    (NullSingletonClass ν → ∀ ε : ℝ, 0 < ε → ∀ᶠ β in atTop,
      ∀ L : ℕ, 0 < L → ∀ per : Bool, dist (sInf (values.{u} ν per σ β L)) 1 < ε) ∧
    (∃ B : ℝ, 1 ≤ B ∧ ∀ β ≥ B, FVExterior.Separation ν σ β) := by
  refine ⟨?_,?_,separation hi hm hv hs hu⟩
  · intro per
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨B,_,N,h⟩ := finite_order hi hm hv hs hu (half_pos he)
    filter_upwards [eventually_ge_atTop (B, max 1 N)] with b hb
    have hl : 0 < b.2 := (le_max_left 1 N).trans hb.2
    exact infimum_close hl he (h b.1 hb.1 b.2 ((le_max_right 1 N).trans hb.2) hl per)
  · intro hν ε he
    obtain ⟨B,_,h⟩ := atomless_order hi hm hv hs hu (half_pos he)
    filter_upwards [eventually_ge_atTop B] with β hβ
    exact fun L hl per => infimum_close hl he (h β hβ L hl per)

end
end FVOrder

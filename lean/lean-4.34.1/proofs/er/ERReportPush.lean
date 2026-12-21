module

public import ERReportFixed
@[expose] public section

open Filter MeasureTheory Finset
open scoped Classical ENNReal Topology BoundedContinuousFunction
noncomputable section

namespace Response.ERLower.ReportFixed

variable {A T : Type} [Fintype A] [Fintype T]
variable {I : T → Type} [∀ t, Fintype (I t)]

def starMass {X : Type} (raw : X → A → ℝ) (y : X) : ℝ :=
  ∑ a, raw y a

theorem starMass_continuous {X : Type} [TopologicalSpace X]
    (raw : C(X,A → ℝ)) : Continuous (starMass raw) :=
  continuous_finsetSum _ (fun a _ => (continuous_apply a).comp raw.continuous)

def posterior {X : Type} (raw : X → A → ℝ) (hn : ∀ y a, 0 ≤ raw y a)
    (fallback : Posterior A) (y : X) : Posterior A :=
  if hz : starMass raw y = 0 then fallback
  else ⟨fun a => raw y a / starMass raw y,
    fun a => div_nonneg (hn y a) (Finset.sum_nonneg (fun b _ => hn y b)),
    by rw [← Finset.sum_div]; exact div_self hz⟩

theorem posterior_apply {X : Type} (raw : X → A → ℝ) (hn : ∀ y a, 0 ≤ raw y a)
    (fallback : Posterior A) (y : X) (a : A) :
    (posterior raw hn fallback y).val a =
      if starMass raw y = 0 then fallback.val a else raw y a / starMass raw y := by
  unfold posterior
  split <;> rfl

theorem posterior_measurable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (raw : C(X,A → ℝ)) (hn : ∀ y a, 0 ≤ raw y a)
    (fallback : Posterior A) : Measurable (posterior raw hn fallback) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro a
  have htest : Measurable (fun y =>
    if starMass raw y = 0 then fallback.val a else raw y a / starMass raw y) :=
    Measurable.ite ((starMass_continuous raw).measurable (measurableSet_singleton 0))
      measurable_const ((measurable_pi_apply a).comp raw.continuous.measurable |>.div
        (starMass_continuous raw).measurable)
  convert htest using 1
  funext y
  exact posterior_apply raw hn fallback y a

def starPush {K : Type} [Fintype K] (Γ : Channel A)
    (raw : C((K → Posterior A),A → ℝ)) (hn : ∀ y a, 0 ≤ raw y a)
    (fallback : Posterior A) : Measure (Posterior A) :=
  (((ProbabilityMeasure.pi (fun _ : K => Γ) : ProbabilityMeasure (K → Posterior A)) :
    Measure (K → Posterior A)).withDensity
      (fun y => ENNReal.ofReal (starMass raw y))).map (posterior raw hn fallback)

theorem starPush_finite {K : Type} [Fintype K] (Γ : Channel A)
    (raw : C((K → Posterior A),A → ℝ)) (hn : ∀ y a, 0 ≤ raw y a)
    (fallback : Posterior A) : IsFiniteMeasure (starPush Γ raw hn fallback) := by
  let m : Measure (K → Posterior A) := (ProbabilityMeasure.pi (fun _ : K => Γ)).toMeasure
  let z : (K → Posterior A) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨starMass raw, starMass_continuous raw⟩
  have : IsFiniteMeasure (m.withDensity (fun y => ENNReal.ofReal (starMass raw y))) := by
    apply isFiniteMeasure_withDensity
    apply ne_of_lt
    calc
      _ ≤ ∫⁻ _y, ENNReal.ofReal ‖z‖ ∂m := by
        apply lintegral_mono
        exact fun y => ENNReal.ofReal_le_ofReal ((le_abs_self (starMass raw y)).trans (z.norm_coe_le_norm y))
      _ < ⊤ := by simp [m]
  unfold starPush
  change IsFiniteMeasure ((m.withDensity (fun y => ENNReal.ofReal (starMass raw y))).map _)
  infer_instance

theorem starPush_read {K : Type} [Fintype K] (Γ : Channel A)
    (raw : C((K → Posterior A),A → ℝ)) (hn : ∀ y a, 0 ≤ raw y a)
    (fallback : Posterior A) (f : (A → ℝ) →ᵇ ℝ) :
    (∫ x, f x.val ∂starPush Γ raw hn fallback) =
      ∫ y, massTest raw f y ∂(ProbabilityMeasure.pi (fun _ : K => Γ)) := by
  unfold starPush
  rw [integral_map_of_stronglyMeasurable (f:=fun x : Posterior A => f x.val)
    (posterior_measurable raw hn fallback)
    (f.continuous.comp continuous_subtypeVal).stronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul
      (starMass_continuous raw).measurable.ennreal_ofReal
        (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) _]
  congr with y
  have hz : 0 ≤ starMass raw y := Finset.sum_nonneg fun a _ => hn y a
  rw [ENNReal.toReal_ofReal hz, smul_eq_mul]
  change starMass raw y * f (posterior raw hn fallback y).val =
    starMass raw y * f (fun a => raw y a / starMass raw y)
  by_cases h : starMass raw y = 0
  · simp only [h, zero_mul]
  · congr 2
    funext a
    rw [posterior_apply, ite_eq_right h]

def updateMeasure (socket : T → ℝ)
    (raw : (t : T) → C(I t → Posterior A,A → ℝ))
    (hn : ∀ t y a, 0 ≤ raw t y a) (fallback : Posterior A) (Γ : Channel A) :
    Measure (Posterior A) :=
  ∑ t, ENNReal.ofReal (socket t) • starPush Γ (raw t) (hn t) fallback

instance updateMeasure_finite (socket : T → ℝ)
    (raw : (t : T) → C(I t → Posterior A,A → ℝ))
    (hn : ∀ t y a, 0 ≤ raw t y a) (fallback : Posterior A) (Γ : Channel A) :
    IsFiniteMeasure (updateMeasure socket raw hn fallback Γ) := by
  have finite (t : T) :
      IsFiniteMeasure (ENNReal.ofReal (socket t) • starPush Γ (raw t) (hn t) fallback) := by
    have := starPush_finite Γ (raw t) (hn t) fallback
    exact (starPush Γ (raw t) (hn t) fallback).smul_finite ENNReal.ofReal_ne_top
  unfold updateMeasure
  infer_instance

theorem updateMeasure_read (socket : T → ℝ) (hs : ∀ t, 0 ≤ socket t)
    (raw : (t : T) → C(I t → Posterior A,A → ℝ))
    (hn : ∀ t y a, 0 ≤ raw t y a) (fallback : Posterior A) (Γ : Channel A)
    (f : (A → ℝ) →ᵇ ℝ) :
    (∫ x, f x.val ∂updateMeasure socket raw hn fallback Γ) =
      updatedTest socket raw Γ f := by
  have finite (t : T) :
      IsFiniteMeasure (ENNReal.ofReal (socket t) • starPush Γ (raw t) (hn t) fallback) := by
    have := starPush_finite Γ (raw t) (hn t) fallback
    exact (starPush Γ (raw t) (hn t) fallback).smul_finite ENNReal.ofReal_ne_top
  unfold updateMeasure updatedTest
  have hInt (t : T) : Integrable (fun x : Posterior A => f x.val)
      (ENNReal.ofReal (socket t) • starPush Γ (raw t) (hn t) fallback) :=
    (f.compContinuous subtypeRead).integrable _
  rw [integral_finsetSum_measure (fun t _ => hInt t)]
  apply Finset.sum_congr rfl
  intro t _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hs t), smul_eq_mul, starPush_read]

local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩
local instance : Countable (A →₀ ℕ) :=
  (show Function.Injective (fun j : A →₀ ℕ => (j : A → ℕ)) from
    fun _ _ h => Finsupp.ext (congrFun h)).countable

/-- Formula (2) implies a.e. measure fixedness for the actual weighted
pushforward. No probability hypothesis on the output is needed:
the zero monomial first proves its mass is one on the limiting law. -/
theorem ae_weighted_fixed_of_multiplier_residual
    {Z : Type} {F : Filter Z} [NeBot F]
    {μ : ProbabilityMeasure (Channel A)} {u : Z → ProbabilityMeasure (Channel A)}
    (hμ : Tendsto u F (𝓝 μ))
    (socket : T → ℝ) (hs : ∀ t, 0 ≤ socket t)
    (raw : (t : T) → C(I t → Posterior A,A → ℝ))
    (hn : ∀ t y a, 0 ≤ raw t y a) (fallback : Posterior A)
    (h : ∀ (j : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ),
      Tendsto (fun n => ∫ Γ, residual socket raw (clippedMonomial j) Γ * g Γ
        ∂(u n : Measure (Channel A))) F (𝓝 0)) :
    ∀ᵐ Γ ∂(μ : Measure (Channel A)),
      updateMeasure socket raw hn fallback Γ = (Γ : Measure (Posterior A)) := by
  have hzero (j : A →₀ ℕ) : ∀ᵐ Γ ∂(μ : Measure (Channel A)),
      residual socket raw (clippedMonomial j) Γ = 0 :=
    event_residual_zero hμ _ (h j)
  have htest : ∀ᵐ Γ ∂(μ : Measure (Channel A)), ∀ j : A →₀ ℕ,
      residual socket raw (clippedMonomial j) Γ = 0 := ae_all_iff.mpr hzero
  filter_upwards [htest] with Γ hΓ
  let W := updateMeasure socket raw hn fallback Γ
  have hread (j : A →₀ ℕ) : (∫ x, clippedMonomial j x.val ∂W) =
      ∫ x, clippedMonomial j x.val ∂(Γ : Measure (Posterior A)) := by
    rw [updateMeasure_read socket hs raw hn fallback]
    exact (sub_eq_zero.mp (hΓ j)).symm
  have h0 : clippedMonomial (0 : A →₀ ℕ) = 1 := by simp [clippedMonomial]
  have hm : (W Set.univ).toReal=1 := by
    have e := hread (0 : A →₀ ℕ)
    rw [h0] at e
    simpa [Measure.real] using e
  have : IsProbabilityMeasure W := by
    constructor
    rw [← ENNReal.ofReal_toReal (measure_ne_top W _),hm,ENNReal.ofReal_one]
  let Λ := W.toProbabilityMeasure
  have e : Λ = Γ := by
    apply QRSColour.compact_report_ext _ _ (coordinates (A := A))
    · intro x y hn'
      by_contra! ht
      apply hn'
      exact Subtype.ext (funext ht)
    · intro j
      have ej := hread j
      simp_rw [clippedMonomial_on_simplex] at ej
      exact ej
  exact congrArg ProbabilityMeasure.toMeasure e

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.updateMeasure_read
#print axioms Response.ERLower.ReportFixed.ae_weighted_fixed_of_multiplier_residual

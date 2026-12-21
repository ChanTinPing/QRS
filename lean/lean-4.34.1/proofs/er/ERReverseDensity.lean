module

public import ERReverseReveal
@[expose] public section

/-! Conditional report densities at every live symbol. At the
posterior update, the paid absolute discrepancy is exactly an
absolute discrepancy of unnormalised star likelihoods. -/
noncomputable section
namespace Response.ERLower.ReportFixed
open Filter MeasureTheory Finset Response.ER Response.ER.Probe Macro
open scoped Classical ENNReal

variable {A : Type} [Fintype A] {d : ℝ} {k l : ℕ}

def likelihood (p : Probe.Law A) (a : A) (q : Posterior A) := q.val a / p.w a

theorem likelihood_cont (p : Probe.Law A) (a : A) : Continuous (likelihood p a) :=
  ((coordinates a).continuous).div_const _

theorem likelihood_nn (p : Probe.Law A) (a : A) (q : Posterior A) :
    0 ≤ likelihood p a q := div_nonneg (q.property.1 _) (p.nonneg _)

theorem likelihood_one {Γ : Channel A} {p : Probe.Law A} (cal : Calibrated Γ p)
    {a : A} (ha : 0 < p.w a) : ∫ q, likelihood p a q ∂Γ.toMeasure = 1 := by
  rw [show likelihood p a = fun q => q.val a / p.w a from rfl,integral_div,cal,div_self ha.ne']

def variation (Γ : Channel A) (p : Probe.Law A) (a b : A) :=
  ∫ q, |likelihood p a q - likelihood p b q| ∂Γ.toMeasure

theorem variation_nn (Γ : Channel A) (p : Probe.Law A) (a b : A) :
    0 ≤ variation Γ p a b := integral_nonneg fun _ => abs_nonneg _

theorem variation_self (Γ : Channel A) (p : Probe.Law A) (a : A) :
    variation Γ p a a = 0 := by simp [variation]

theorem paid_variation {Γ : Channel A} {p : Probe.Law A} (cal : Calibrated Γ p)
    {a b : A} (ha : 0 < p.w a) (hb : 0 < p.w b) (c : ℝ) :
    p.w a * variation Γ p a b ≤
      (∫ q, |q.val a - c*q.val b| ∂Γ.toMeasure) + |p.w a - c*p.w b| := by
  have int {f : Posterior A → ℝ} (hf : Continuous f) : Integrable f Γ.toMeasure :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ia := int ((likelihood_cont p a).sub (likelihood_cont p b)).abs
  have ic : Integrable (fun q : Posterior A => |q.val a - c*q.val b|) Γ.toMeasure :=
    int (((coordinates a).continuous.sub (continuous_const.mul (coordinates b).continuous)).abs)
  have ie := (int (likelihood_cont p b)).const_mul |p.w a - c*p.w b|
  rw [variation,← integral_const_mul]
  refine (integral_mono (ia.const_mul _) (ic.add ie) ?_).trans_eq ?_
  · intro q
    have eq : p.w a * (likelihood p a q - likelihood p b q) =
        q.val a - c*q.val b - (p.w a-c*p.w b)*likelihood p b q := by
      unfold likelihood
      field_simp
      ring
    change p.w a * |likelihood p a q - likelihood p b q| ≤ |q.val a - c*q.val b| + |p.w a-c*p.w b| * likelihood p b q
    conv_lhs => rw [← abs_of_pos ha,← abs_mul,eq]
    simpa only [abs_mul,abs_of_nonneg (likelihood_nn p b q)] using
      abs_sub (q.val a-c*q.val b) ((p.w a-c*p.w b)*likelihood p b q)
  simp only [Pi.add_apply]
  rw [integral_add ic ie,integral_const_mul,likelihood_one cal hb,mul_one]

theorem star_difference {I : Type} [Fintype I] (Γ : Channel A)
    (raw : C((I → Posterior A),A → ℝ)) (hn : ∀ y a, 0 ≤ raw y a)
    (fallback : Posterior A) (a b : A) (c : ℝ) :
    (∫ q, |q.val a - c * q.val b| ∂starPush Γ raw hn fallback) =
      ∫ y, |raw y a - c * raw y b| ∂(ProbabilityMeasure.pi (fun _ : I => Γ)).toMeasure := by
  have cf : Continuous (fun q : Posterior A => |q.val a - c * q.val b|) :=
    ((coordinates a).continuous.sub (continuous_const.mul (coordinates b).continuous)).abs
  unfold starPush
  rw [integral_map_of_stronglyMeasurable (posterior_measurable raw hn fallback)
    cf.stronglyMeasurable,integral_withDensity_eq_integral_toReal_smul
      (starMass_continuous raw).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  congr with y
  have hz : 0 ≤ starMass raw y := sum_nonneg fun a _ => hn y a
  rw [ENNReal.toReal_ofReal hz, smul_eq_mul]
  have pay (s : A) : starMass raw y * (posterior raw hn fallback y).val s = raw y s := by
    by_cases h : starMass raw y = 0
    · have h₀ : raw y s ≤ 0 := (single_le_sum (f:=raw y)
        (fun i _ => hn y i) (mem_univ s)).trans_eq h
      rw [h,zero_mul,le_antisymm h₀ (hn y s)]
    rw [posterior_apply,ite_eq_right h,mul_div_cancel₀ _ h]
  rw [← abs_of_nonneg hz,← abs_mul,mul_sub,pay,mul_left_comm,pay]

theorem fixed_bill (hd : 0 < d) (π : Stars l A k) (rev : A → A)
    (Γ : Channel A) (fallback : Posterior A) (fix : Γ.toMeasure = macroUpdate hd π rev fallback Γ)
    (a b : A) (c : ℝ) :
    (∫ q, |q.val a - c * q.val b| ∂Γ.toMeasure) =
      ∑ t : FactoryPort l, socketWeight hd t *
        ∫ y, |macroRaw hd π rev t y a - c * macroRaw hd π rev t y b|
          ∂(ProbabilityMeasure.pi (fun _ : OtherPorts t.2 => Γ)).toMeasure := by
  have cf : Continuous (fun q : Posterior A => |q.val a - c * q.val b|) :=
    ((coordinates a).continuous.sub (continuous_const.mul (coordinates b).continuous)).abs
  rw [fix,macroUpdate,updateMeasure,integral_finsetSum_measure]
  · simp_rw [integral_smul_measure,ENNReal.toReal_ofReal (socketWeight_nonneg hd _),
      smul_eq_mul,star_difference]
  intro t _
  have := starPush_finite Γ (macroRaw hd π rev t) (macroRaw_nonneg hd π rev t) fallback
  exact (cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).smul_measure
    ENNReal.ofReal_ne_top

#print axioms fixed_bill
#print axioms paid_variation
end Response.ERLower.ReportFixed

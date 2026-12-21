module

public import SATReversePoissonMoment
public import SATReverseBareWarning
@[expose] public section

/-! All fixed inverse powers of the selected SAT law, bootstrapped
directly from its stationary two-arm definition. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open Set MeasureTheory ProbabilityTheory Filter Response.ER Real
open Response.SATModel Response.SATModel.EnergyBridge

namespace Response.SATModel.ReverseReport

def invGapPower (m : ℕ) (x : UnitInterval) : ℝ := ((1-x.val)⁻¹)^m
def invArmPower (m : ℕ) (x : UnitInterval) : ℝ := (x.val⁻¹)^m
def invClausePower (m : ℕ) (x : Response.SAT.Input) : ℝ := ((Response.SAT.stay x)⁻¹)^m

theorem invGapPower_measurable (m : ℕ) : Measurable (invGapPower m) :=
  ((measurable_const.sub measurable_subtypeVal).inv).pow_const _

theorem invArmPower_measurable (m : ℕ) : Measurable (invArmPower m) :=
  (measurable_subtypeVal.inv).pow_const _

theorem invClausePower_measurable (m : ℕ) : Measurable (invClausePower m) := by
  unfold invClausePower Response.SAT.stay
  fun_prop

theorem invGapPower_nonneg (m : ℕ) (x : UnitInterval) : 0 ≤ invGapPower m x :=
  pow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr x.property.2)) _

theorem invArmPower_nonneg (m : ℕ) (x : UnitInterval) : 0 ≤ invArmPower m x :=
  pow_nonneg (inv_nonneg.mpr x.property.1) _

theorem invClausePower_nonneg (m : ℕ) (x : Response.SAT.Input) : 0 ≤ invClausePower m x :=
  pow_nonneg (inv_nonneg.mpr (Response.SAT.stay_mem x).1) _

theorem invClause_doubling (m : ℕ) (p : Response.SAT.Input)
    (hx : p.1.val<1) (hy : p.2.val<1) :
    invClausePower (2*m) p ≤ invGapPower m p.1 * invGapPower m p.2 := by
  have h₁ : 0 < 1-p.1.val := sub_pos.mpr hx
  have h₂ : 0 < 1-p.2.val := sub_pos.mpr hy
  have hX : 1-p.1.val ≤ Response.SAT.stay p := by
    unfold Response.SAT.stay
    exact sub_le_sub_left (mul_le_of_le_one_right p.1.property.1 p.2.property.2) _
  have hY : 1-p.2.val ≤ Response.SAT.stay p := by
    unfold Response.SAT.stay
    exact sub_le_sub_left (mul_le_of_le_one_left p.2.property.1 p.1.property.2) _
  have hp : 0<Response.SAT.stay p := h₁.trans_le hX
  have hm : (1-p.1.val)*(1-p.2.val) ≤ (Response.SAT.stay p)^2 := by
    rw [pow_two]
    exact mul_le_mul hX hY h₂.le hp.le
  have hm' := one_div_le_one_div_of_le (mul_pos h₁ h₂) hm
  have hv : ((Response.SAT.stay p)⁻¹)^2 ≤ (1-p.1.val)⁻¹ * (1-p.2.val)⁻¹ := by
    simpa only [one_div,mul_inv_rev,pow_succ,pow_zero,one_mul,mul_comm] using hm'
  simpa only [invClausePower,invGapPower,pow_mul,mul_pow] using
    (pow_le_pow_left₀ (pow_nonneg (inv_nonneg.mpr hp.le) 2) hv m)

theorem report_invGap_bound (m : ℕ) (a b : UnitInterval) :
    invGapPower m (Response.SAT.report a b) ≤ 1+invArmPower m a := by
  rcases a.property.1.eq_or_lt with ha|ha
  · have he : a.val=0 := ha.symm
    rcases b.property.1.eq_or_lt with hb|hb
    · change ((1-Response.SAT.update a.val b.val)⁻¹)^m ≤ 1+(a.val⁻¹)^m
      rw [he,← hb]
      simp [Response.SAT.update,Response.SAT.force,Response.SAT.W]
    · change ((1-Response.SAT.update a.val b.val)⁻¹)^m ≤ 1+(a.val⁻¹)^m
      simp [he,Response.SAT.update,Response.SAT.force,Response.SAT.W,hb.ne']
  · let w := Response.SAT.W a.val b.val
    have hw : 0 < w := ha.trans_le (by
      change a.val ≤ Response.SAT.W a.val b.val
      rw [Response.SAT.balance]
      exact le_add_of_nonneg_right (Response.SAT.fires a b).property.1)
    have hw1 : w≤1 := (Response.SAT.alive a b).property.2
    have hW : 1-(Response.SAT.report a b).val = a.val/w := by
      change 1-Response.SAT.update a.val b.val = a.val/w
      unfold Response.SAT.update
      have hW : w=a.val+Response.SAT.force a.val b.val := Response.SAT.balance _ _
      change 1-Response.SAT.force a.val b.val / w = a.val/w
      field_simp [hw.ne']
      linarith only [hW]
    have he : a.val ≤ 1-(Response.SAT.report a b).val := by
      rw [hW]
      exact (le_div_iff₀ hw).mpr (mul_le_of_le_one_right ha.le hw1)
    have hi := one_div_le_one_div_of_le ha he
    unfold invGapPower invArmPower
    have hb := pow_le_pow_left₀ (inv_nonneg.mpr (ha.le.trans he)) (by simpa [one_div] using hi) m
    exact hb.trans (le_add_of_nonneg_left (by norm_num))

theorem inverse_gap_doubling {ρ : Law} (hρ : Response.SAT.Regular ρ)
    {d : ℝ} (hd : 0≤d) (hstat : Response.SAT.scalar d ρ = ρ) (m : ℕ)
    (hm : Integrable (invGapPower m) ρ.toMeasure) :
    Integrable (invGapPower (2*m)) ρ.toMeasure := by
  let pair := Response.SAT.independent ρ ρ
  have hPair : Integrable (invClausePower (2*m)) pair := by
    have hp : Integrable (fun z : Response.SAT.Input => invGapPower m z.1 * invGapPower m z.2) pair :=
      hm.mul_prod hm
    refine hp.mono' (invClausePower_measurable _).aestronglyMeasurable ?_
    have hF : ∀ᵐ z : Response.SAT.Input ∂pair,z.1.val < 1 :=
      Measure.quasiMeasurePreserving_fst.ae hρ.1
    have hS : ∀ᵐ z : Response.SAT.Input ∂pair,z.2.val < 1 :=
      Measure.quasiMeasurePreserving_snd.ae hρ.1
    filter_upwards [hF,hS] with z hz ht
    rw [Real.norm_eq_abs,abs_of_nonneg (invClausePower_nonneg _ _)]
    exact invClause_doubling m z hz ht
  let ν : ProbabilityMeasure Response.SAT.Input := ⟨pair,inferInstance⟩
  have hProd := counted_prod_integrable ν (invClausePower_measurable _) hPair (invClausePower_nonneg _) hd
  have hA : Integrable (invArmPower (2*m)) (Response.SAT.armPrior d ρ).toMeasure := by
    have hMap := counted_readArm ρ d
    rw [physicalArm_prior_Poisson] at hMap
    rw [← hMap]
    refine (integrable_map_measure (invArmPower_measurable _).aestronglyMeasurable
      bareArmValue_meas.aemeasurable).mpr ?_
    have he : invArmPower (2*m) ∘ bareArmValue = armProd (invClausePower (2*m)) := by
      funext x
      rcases x with ⟨k,x⟩
      simp [invArmPower,invClausePower,armProd,bareArmValue,physicalArm,Response.SAT.arm,← Finset.prod_pow]
    rwa [he]
  rw [← hstat]
  change Integrable (invGapPower (2*m)) ((Response.SAT.independent (Response.SAT.armPrior d ρ)
    (Response.SAT.armPrior d ρ)).map (Function.uncurry Response.SAT.report))
  apply (integrable_map_measure (invGapPower_measurable _).aestronglyMeasurable
    Response.SAT.report_meas.aemeasurable).mpr
  have hD : Integrable (fun z : Response.SAT.Input => 1+invArmPower (2*m) z.1)
      (Response.SAT.independent (Response.SAT.armPrior d ρ) (Response.SAT.armPrior d ρ)) :=
    (integrable_const 1).add (hA.comp_fst (Response.SAT.armPrior d ρ).toMeasure)
  apply hD.mono' ((invGapPower_measurable _).comp Response.SAT.report_meas).aestronglyMeasurable
  exact Eventually.of_forall (fun z => by
    change ‖invGapPower (2*m) (Response.SAT.report z.1 z.2)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (invGapPower_nonneg _ _)]
    exact report_invGap_bound _ _ _)

theorem boundary_inverse_gap_pow (m : ℕ) : Integrable (invGapPower m) Boundary.prior.toMeasure := by
  have hin (k : ℕ) : Integrable (invGapPower (2^k)) Boundary.prior.toMeasure := by
    induction k with
    | zero =>
      rw [pow_zero]
      unfold invGapPower
      simpa only [pow_one] using Boundary.regular.2
    | succ k hk =>
      rw [pow_succ,mul_comm]
      exact inverse_gap_doubling Boundary.regular Boundary.rate_pos.le Boundary.stationary _ hk
  refine (hin m).mono' (invGapPower_measurable _).aestronglyMeasurable ?_
  filter_upwards [Boundary.regular.1] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (invGapPower_nonneg _ _)]
  unfold invGapPower
  apply pow_le_pow_right₀ _ m.lt_two_pow_self.le
  exact (one_le_inv₀ (sub_pos.mpr hx)).2 (sub_le_self _ x.property.1)

theorem actual_bare_inverse_gap_pow (m : ℕ) :
    Integrable (fun p : WholeHalf => invGapPower m (p 0)) wholeBareLaw := by
  have hm : Measure.map (fun p : WholeHalf => p 0) wholeBareLaw = Boundary.prior.toMeasure :=
    wholeBareLaw_readField 0
  apply (integrable_map_measure (invGapPower_measurable m).aestronglyMeasurable
    (measurable_pi_apply 0).aemeasurable).mp
  rw [hm]
  exact boundary_inverse_gap_pow m

theorem actual_clause_inverse_gap_pow (m : ℕ) :
    Integrable (fun p : Response.SAT.Input => invGapPower m (Response.SAT.mult p.1 p.2))
      (Response.SAT.independent Boundary.prior Boundary.prior) := by
  let ν := Response.SAT.independent Boundary.prior Boundary.prior
  have hm := (boundary_inverse_gap_pow m).comp_fst Boundary.prior.toMeasure
  refine hm.mono' ((invGapPower_measurable m).comp
    Response.SAT.mult_cont.measurable).aestronglyMeasurable ?_
  have hReg : ∀ᵐ p : Response.SAT.Input ∂ν,p.1.val<1 :=
    Measure.quasiMeasurePreserving_fst.ae Boundary.regular.1
  filter_upwards [hReg] with p hp
  rw [Real.norm_eq_abs,abs_of_nonneg (invGapPower_nonneg m _)]
  unfold invGapPower
  apply pow_le_pow_left₀
  · exact inv_nonneg.mpr (sub_nonneg.mpr (Response.SAT.mult p.1 p.2).property.2)
  · have hv : p.1.val*p.2.val ≤ p.1.val := mul_le_of_le_one_right p.1.property.1 p.2.property.2
    exact inv_anti₀ (sub_pos.mpr hp) (sub_le_sub_left hv 1)

#print axioms actual_bare_inverse_gap_pow
#print axioms actual_clause_inverse_gap_pow
#print axioms inverse_gap_doubling
#print axioms boundary_inverse_gap_pow
end Response.SATModel.ReverseReport

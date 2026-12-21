module

public import SATReverseAtomOrigin
public import SATEnergyTrueArmJensen
@[expose] public section

/-! The genuine zero-field atom is small on the selected stationary
prior. This is an exact Poisson no-fertile fixed point, not a numerical
sample of small fields. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open Set MeasureTheory ProbabilityTheory Filter Finset Response.ER Real
open Response.SATModel.EnergyBridge Response.SATModel
namespace Response.SATModel.ReverseReport

theorem positiveField_actual_report (a b : UnitInterval) (hb : 0<b.val) :
    positiveField (Response.SAT.report a b) = 1-armIdle a := by
  have hw : 0<Response.SAT.W a.val b.val := by
    unfold Response.SAT.W
    nlinarith only [hb,mul_nonneg a.property.1 (sub_nonneg.mpr b.property.2)]
  by_cases h : a.val=1
  · simp [positiveField,armIdle,h,Response.SAT.report,Response.SAT.update,Response.SAT.force]
  · have ha : a.val<1 := lt_of_le_of_ne a.property.2 h
    have hp : 0<(Response.SAT.report a b).val := by
      change 0<Response.SAT.force a.val b.val/Response.SAT.W a.val b.val
      exact div_pos (mul_pos (sub_pos.mpr ha) hb) hw
    simp [positiveField,armIdle,h,hp]

theorem true_positive_stationary_atom (ρ : Law) {d : ℝ} (hd : 0≤d)
    (hr : Response.SAT.Regular ρ) (hs : Response.SAT.scalar d ρ=ρ) :
    let s := ∫ x,positiveField x ∂ρ.toMeasure
    s=1-exp (-d*s^2) := by
  let ν := (Response.SAT.armPrior d ρ).toMeasure
  have hμ : Measure.map (Function.uncurry Response.SAT.report) (ν.prod ν) = ρ.toMeasure :=
    congrArg (fun q : Law => q.toMeasure) hs
  have hp : (∫ x,positiveField x ∂ρ.toMeasure) =
      ∫ p : Response.SAT.Input,positiveField (Response.SAT.report p.1 p.2) ∂ν.prod ν := by
    rw [← hμ,integral_map Response.SAT.report_meas.aemeasurable positiveField_measurable.aestronglyMeasurable]
    rfl
  have hB : ∀ᵐ p : Response.SAT.Input ∂ν.prod ν,0<p.2.val :=
    Measure.quasiMeasurePreserving_snd.ae (positive_arm_of_regular ρ d hr.1)
  have hi : Integrable armIdle ν :=
    (integrable_const 1).mono' armIdle_measurable.aestronglyMeasurable (Eventually.of_forall fun x => by
      by_cases hx : x.val=1 <;> simp [armIdle,hx])
  have ha : (∫ p : Response.SAT.Input,positiveField (Response.SAT.report p.1 p.2) ∂ν.prod ν) =
      ∫ p : Response.SAT.Input,1-armIdle p.1 ∂ν.prod ν := by
    apply integral_congr_ae
    filter_upwards [hB] with p hb
    exact positiveField_actual_report _ _ hb
  dsimp only
  calc
    _ = 1-(∫ a,armIdle a ∂ν) := by
      rw [hp,ha,integral_sub (integrable_const _) (hi.comp_fst ν),integral_fun_fst]
      simp only [integral_const,probReal_univ,smul_eq_mul,one_mul]
    _ = _ := congrArg (fun v : ℝ => 1-v) (true_idle_arm_mean ρ hd)

theorem true_positive_initial : (42/100:ℝ) ≤ ∫ x,positiveField x ∂Boundary.prior.toMeasure := by
  have ht := (Field.endpoints Boundary.in_box (r := (1,4291990799,4291995953)) (by decide +kernel)).1
  change (4291990799:ℤ) ≤ (10000000000:ℝ)*moment Boundary.prior 1 at ht
  rw [moment] at ht
  simp only [pow_one,Int.cast_ofNat] at ht
  have hp : Integrable positiveField Boundary.prior.toMeasure :=
    (integrable_const 1).mono' positiveField_measurable.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (positiveField_range x).1]
        exact (positiveField_range x).2)
  have hv : Integrable (Subtype.val : UnitInterval → ℝ) Boundary.prior.toMeasure :=
    (integrable_const 1).mono' measurable_subtypeVal.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg x.property.1]; exact x.property.2)
  have hm := integral_mono hv hp (fun x => by
    by_cases hx : 0<x.val
    · simpa [positiveField,hx] using x.property.2
    · have h0 : x.val=0 := le_antisymm (le_of_not_gt hx) x.property.1
      simp [positiveField,h0])
  linarith only [ht,hm]

private theorem actual_rate_above : (32/5:ℝ)≤Boundary.rate := by
  have h := Boundary.density_range.1
  norm_num [Boundary.rate,Field.lower] at *
  linarith

private theorem atom_update_step {s d a b : ℝ} {n : ℕ}
    (hs : s=1-exp (-d*s^2)) (hd : 0≤d)
    (ha : 0≤a) (hsa : a≤s) (hb : b<1)
    (hpoly : 1/(1-b) < ∑ i ∈ range n, (d*a^2)^i / i.factorial) :
    b<s := by
  have h := hpoly.trans_le (Real.sum_le_exp_of_nonneg (mul_nonneg hd (sq_nonneg _)) n)
  have he := h.trans_le (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hsa _) hd))
  have hInv : exp (-d*s^2)<1-b := by
    rw [show -d*s^2= -(d*s^2) by ring,Real.exp_neg]
    have hprod := (div_lt_iff₀ (sub_pos.mpr hb)).mp he
    rw [← one_div]
    exact (div_lt_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using hprod)
  linarith only [hs,hInv]

theorem true_positive_atom_high :
    (99/100:ℝ)<∫ x,positiveField x ∂Boundary.prior.toMeasure := by
  let s := ∫ x,positiveField x ∂Boundary.prior.toMeasure
  let d := Boundary.rate
  have hs := true_positive_stationary_atom Boundary.prior Boundary.rate_pos.le Boundary.regular Boundary.stationary
  change s=1-exp (-d*s^2) at hs
  have hd := actual_rate_above
  have hD (a : ℝ) : (32/5:ℝ)*a^2 ≤ d*a^2 :=
    mul_le_mul_of_nonneg_right hd (sq_nonneg a)
  have step {a b : ℝ} (ha : 0≤a) (hsa : a≤s) (hb : b<1)
      (h : 1/(1-b) < ∑ i ∈ range 8, ((32/5:ℝ)*a^2)^i / i.factorial) : b<s := by
    refine atom_update_step hs Boundary.rate_pos.le ha hsa hb (n:=8) (h.trans_le ?_)
    apply sum_le_sum
    intro i _
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (hD a) i) (by positivity)
  have h1 : (67/100:ℝ)<s := step (by norm_num) true_positive_initial (by norm_num)
    (by norm_num [Finset.sum_range_succ,Nat.factorial])
  have h2 : (94/100:ℝ)<s := step (by norm_num) h1.le (by norm_num)
    (by norm_num [Finset.sum_range_succ,Nat.factorial])
  exact step (by norm_num) h2.le (by norm_num) (by norm_num [Finset.sum_range_succ,Nat.factorial])

#print axioms true_positive_stationary_atom
#print axioms true_positive_atom_high
end Response.SATModel.ReverseReport

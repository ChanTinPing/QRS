module

public import Response.SATSign.ActualOrbit
public import Response.SATSign.PriorPowers
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
@[expose] public section

namespace Response.SATSign
set_option maxHeartbeats 2000000
open Response.ER (Law UnitInterval)
open Response.SATModel (moment invMoment)
open Response.SAT (Regular independent pushScalar priorBranch armPrior)
open MeasureTheory Finset Filter
open scoped ENNReal Topology

noncomputable def pairInv (ρ : Law) : ℝ :=
  ∫ p, (Response.SAT.stay p)⁻¹ ∂independent ρ ρ

theorem pairInv_integrable {ρ : Law} (hr : Regular ρ) :
    Integrable (fun p => (Response.SAT.stay p)⁻¹) (independent ρ ρ) := by
  have h : Integrable (fun p : UnitInterval × UnitInterval => (1-p.1.val)⁻¹)
      (independent ρ ρ) := by
    unfold independent
    simpa using (hr.2.mul_prod (integrable_const (1:ℝ) (μ := ρ.toMeasure)))
  apply h.mono' (by unfold Response.SAT.stay; fun_prop)
  have hp : ∀ᵐ p : UnitInterval × UnitInterval ∂independent ρ ρ, p.1.val<1 :=
    Measure.quasiMeasurePreserving_fst.ae hr.1
  filter_upwards [hp] with p hp
  have h0 := sub_pos.mpr hp
  have h1 : 1-p.1.val ≤ Response.SAT.stay p := by
    unfold Response.SAT.stay
    linarith [mul_le_of_le_one_right p.1.property.1 p.2.property.2]
  have h2 := h0.trans_le h1
  rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr h2.le)]
  simpa only [one_div] using (one_div_le_one_div_of_le h0 h1)

theorem pairInv_series {ρ : Law} (hr : Regular ρ) :
    pairInv ρ = ∑' j, (moment ρ j)^2 := by
  let F (j : ℕ) (p : UnitInterval × UnitInterval) := (p.1.val*p.2.val)^j
  have hInt (j : ℕ) : Integrable (F j) (independent ρ ρ) :=
    Response.SAT.compact_int (by unfold F; fun_prop)
  have hmean (j : ℕ) : (∫ p,F j p ∂independent ρ ρ) = (moment ρ j)^2 := by
    unfold F independent moment
    simp_rw [mul_pow]
    rw [integral_prod_mul (fun x : UnitInterval => x.val^j) (fun x : UnitInterval => x.val^j), pow_two]
  have hn (j : ℕ) (p : UnitInterval × UnitInterval) : ‖F j p‖ = F j p :=
    Real.norm_of_nonneg (by unfold F; exact pow_nonneg (mul_nonneg p.1.property.1 p.2.property.1) _)
  have hs₀ := (true_squared_tail ⟨hr,show invMoment ρ ≤ invMoment ρ from le_rfl⟩ 0).1
  have hs : Summable (fun j => (moment ρ j)^2) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [zero_add] using hs₀
  have hiNorm : Summable (fun j => ∫ p,‖F j p‖ ∂independent ρ ρ) := by
    simpa only [hn,hmean] using hs
  have hEq := (integral_tsum_of_summable_integral_norm hInt hiNorm)
  simp_rw [hmean] at hEq
  rw [hEq]
  unfold pairInv
  have hp : ∀ᵐ p : UnitInterval × UnitInterval ∂independent ρ ρ, p.1.val<1 :=
    Measure.quasiMeasurePreserving_fst.ae hr.1
  apply integral_congr_ae
  filter_upwards [hp] with p hp
  unfold F Response.SAT.stay
  have h0 : 0 ≤ p.1.val*p.2.val := mul_nonneg p.1.property.1 p.2.property.1
  have h1 := (mul_le_of_le_one_right p.1.property.1 p.2.property.2).trans_lt hp
  exact (tsum_geometric_of_lt_one h0 h1).symm

theorem pairInv_decomp {ρ : Law} (hr : Regular ρ) :
    pairInv ρ - 1 = (moment ρ 1)^2 + ∑' j,(moment ρ (j+2))^2 := by
  have hs₂ := (true_squared_tail ⟨hr,show invMoment ρ ≤ invMoment ρ from le_rfl⟩ 1).1
  have hs : Summable (fun j => (moment ρ j)^2) := by
    apply (summable_nat_add_iff 2).mp
    simpa only [show ∀ j : ℕ, 1+j+1=j+2 by intro; omega] using hs₂
  have hh := hs.sum_add_tsum_nat_add 2
  simp only [sum_range_succ, sum_range_zero,moment_zero, one_pow,zero_add] at hh
  rw [pairInv_series hr]
  linarith


noncomputable def invValue (x : UnitInterval) : ℝ := x.val⁻¹

theorem invValue_meas : Measurable invValue := by unfold invValue; fun_prop

theorem invValue_nonneg (x : UnitInterval) : 0 ≤ invValue x :=
  inv_nonneg.mpr x.property.1

theorem pairInv_push {ρ : Law} (hr : Regular ρ) :
    Integrable invValue (pushScalar Response.SAT.avoid_cont ρ ρ).toMeasure ∧
      (∫ x, invValue x ∂(pushScalar Response.SAT.avoid_cont ρ ρ).toMeasure) = pairInv ρ := by
  have hm : (pushScalar Response.SAT.avoid_cont ρ ρ).toMeasure =
      (independent ρ ρ).map (Function.uncurry Response.SAT.avoid) := rfl
  rw [hm]
  constructor
  · exact (integrable_map_measure invValue_meas.aestronglyMeasurable
      Response.SAT.avoid_cont.measurable.aemeasurable).2 (pairInv_integrable hr)
  · exact integral_map Response.SAT.avoid_cont.measurable.aemeasurable
      invValue_meas.aestronglyMeasurable

theorem priorBranch_inv {ρ : Law} (hr : Regular ρ) (n : ℕ) :
    Integrable invValue (priorBranch ρ n).toMeasure ∧
      (∫ x, invValue x ∂(priorBranch ρ n).toMeasure) = (pairInv ρ)^n := by
  induction n with
  | zero =>
    change Integrable invValue (Measure.dirac Response.SAT.fullValue) ∧
      (∫ x, invValue x ∂Measure.dirac Response.SAT.fullValue) = _
    constructor
    · exact integrable_dirac (by simp)
    · simp [invValue,Response.SAT.fullValue]
  | succ n ih =>
    let P := priorBranch ρ n
    let Q := pushScalar Response.SAT.avoid_cont ρ ρ
    have hm : (priorBranch ρ (n+1)).toMeasure =
        (independent P Q).map (Function.uncurry Response.SAT.mult) := rfl
    have hh := pairInv_push hr
    rw [hm]
    constructor
    · apply (integrable_map_measure invValue_meas.aestronglyMeasurable
        Response.SAT.mult_cont.measurable.aemeasurable).2
      have hI := ih.1.mul_prod hh.1
      convert hI using 1
      · funext p
        change (p.1.val*p.2.val)⁻¹ = p.1.val⁻¹*p.2.val⁻¹
        exact mul_inv _ _
      · rfl
    · rw [integral_map Response.SAT.mult_cont.measurable.aemeasurable
        invValue_meas.aestronglyMeasurable]
      have hf : (fun p : UnitInterval × UnitInterval => invValue ((Function.uncurry Response.SAT.mult) p))
          = (fun p => invValue p.1*invValue p.2) := by
        funext p
        exact mul_inv _ _
      rw [hf]
      unfold independent
      rw [integral_prod_mul invValue invValue]
      exact congrArg₂ (·*·) ih.2 hh.2

theorem armPrior_inv {ρ : Law} {rate : ℝ} (hr : Regular ρ) (hd : 0 ≤ rate) :
    Integrable invValue (armPrior rate ρ).toMeasure ∧
      (∫ x, invValue x ∂(armPrior rate ρ).toMeasure) = Real.exp (rate*(pairInv ρ-1)) := by
  let A := pairInv ρ
  have hh (n : ℕ) := priorBranch_inv hr n
  have hs := (NormedSpace.expSeries_div_hasSum_exp (rate*A)).mul_left (Real.exp (-rate))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, show -rate+rate*A=rate*(A-1) by ring] at hs
  have he (n : ℕ) :
      Response.ER.poissonMass rate n * ∫ x, invValue x ∂(priorBranch ρ n).toMeasure =
      Real.exp (-rate)*((rate*A)^n / (n.factorial:ℝ)) := by
    rw [(hh n).2, Response.ER.poissonMass,mul_pow]
    dsimp [A]
    ring
  have hInt : Integrable invValue (armPrior rate ρ).toMeasure := by
    change Integrable invValue (Measure.sum (fun n =>
      ENNReal.ofReal (Response.ER.poissonMass (max rate 0) n) • (priorBranch ρ n).toMeasure))
    rw [max_eq_left hd]
    apply integrable_sum_measure
    · intro n
      exact (hh n).1.smul_measure ENNReal.ofReal_ne_top
    · simp_rw [Real.norm_eq_abs, abs_of_nonneg (invValue_nonneg _)]
      simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (Response.ER.mass_nonneg hd _),
        smul_eq_mul, he]
      exact hs.summable
  refine ⟨hInt,?_⟩
  have ht := Response.SAT.poisson_sum rate (priorBranch ρ) hInt
  rw [max_eq_left hd] at ht
  exact ht.unique (hs.congr_fun fun n => he n)


theorem positive_avoid {ρ : Law} (hr : Regular ρ) :
    ∀ᵐ x ∂(pushScalar Response.SAT.avoid_cont ρ ρ).toMeasure, 0 < x.val := by
  have hm : (pushScalar Response.SAT.avoid_cont ρ ρ).toMeasure =
      (independent ρ ρ).map (Function.uncurry Response.SAT.avoid) := rfl
  rw [hm, ae_map_iff Response.SAT.avoid_cont.measurable.aemeasurable
    (measurableSet_lt measurable_const measurable_subtypeVal)]
  have hf : ∀ᵐ p : UnitInterval × UnitInterval ∂independent ρ ρ,p.1.val<1 :=
    Measure.quasiMeasurePreserving_fst.ae hr.1
  filter_upwards [hf] with p hp
  change 0 < 1-p.1.val*p.2.val
  exact sub_pos.mpr ((mul_le_of_le_one_right p.1.property.1 p.2.property.2).trans_lt hp)

theorem positive_branch {ρ : Law} (hr : Regular ρ) (n : ℕ) :
    ∀ᵐ x ∂(priorBranch ρ n).toMeasure, 0 < x.val := by
  induction n with
  | zero =>
    change ∀ᵐ x ∂Measure.dirac Response.SAT.fullValue, 0 < x.val
    simp [Response.SAT.fullValue]
  | succ n ih =>
    let P := priorBranch ρ n
    let Q := pushScalar Response.SAT.avoid_cont ρ ρ
    have hm : (priorBranch ρ (n+1)).toMeasure =
        (independent P Q).map (Function.uncurry Response.SAT.mult) := rfl
    rw [hm, ae_map_iff Response.SAT.mult_cont.measurable.aemeasurable
      (measurableSet_lt measurable_const measurable_subtypeVal)]
    have hP : ∀ᵐ p : UnitInterval × UnitInterval ∂independent P Q,0<p.1.val :=
      Measure.quasiMeasurePreserving_fst.ae ih
    have hQ : ∀ᵐ p : UnitInterval × UnitInterval ∂independent P Q,0<p.2.val :=
      Measure.quasiMeasurePreserving_snd.ae (positive_avoid hr)
    filter_upwards [hP,hQ] with p hp hq
    exact mul_pos hp hq

theorem positive_arm {ρ : Law} (hr : Regular ρ) (rate : ℝ) :
    ∀ᵐ x ∂(armPrior rate ρ).toMeasure, 0 < x.val := by
  change ∀ᵐ x ∂Measure.sum (fun n =>
    ENNReal.ofReal (Response.ER.poissonMass (max rate 0) n) • (priorBranch ρ n).toMeasure), 0 < x.val
  exact Measure.ae_sum_iff.2 (fun n => Measure.ae_smul_measure (positive_branch hr n) _)

theorem update_inv_formula {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    0 < 1-Response.SAT.update a b ∧
    (1-Response.SAT.update a b)⁻¹ = 1+(a⁻¹-1)*b := by
  have hw := Response.SAT.W_pos ha hb hb'
  have h : 1-Response.SAT.update a b = a/Response.SAT.W a b := by
    unfold Response.SAT.update
    field_simp [hw.ne']
    linarith [Response.SAT.balance a b]
  rw [h]
  constructor
  · exact div_pos ha hw
  · unfold Response.SAT.W
    rw [inv_div]
    field_simp [ha.ne']
    ring

theorem scalar_inverse_budget {ρ : Law} {rate : ℝ} (hr : Regular ρ) (hd : 0 ≤ rate) :
    Regular (Response.SAT.scalar rate ρ) ∧
    invMoment (Response.SAT.scalar rate ρ) =
      1+Real.exp (rate*(∑' n,(moment ρ (n+2))^2))-Real.exp (-rate*(moment ρ 1)^2) := by
  let P := armPrior rate ρ
  let ν := independent P P
  let Ψ := fun p : UnitInterval × UnitInterval => (1-(Function.uncurry Response.SAT.report p).val)⁻¹
  let F := fun p : UnitInterval × UnitInterval => 1+(invValue p.1-1)*p.2.val
  have hp : ∀ᵐ p : UnitInterval × UnitInterval ∂ν, 0 < p.1.val :=
    Measure.quasiMeasurePreserving_fst.ae (positive_arm hr rate)
  have hmap : (Response.SAT.scalar rate ρ).toMeasure = ν.map (Function.uncurry Response.SAT.report) := rfl
  have he : Ψ =ᵐ[ν] F := by
    filter_upwards [hp] with p hp
    exact (update_inv_formula hp p.2.property.1 p.2.property.2).2
  have hInv := armPrior_inv hr hd
  have hF' : Integrable (fun p : UnitInterval × UnitInterval => (invValue p.1-1)*p.2.val) ν := by
    exact (hInv.1.sub (integrable_const 1)).mul_prod
      (Response.SAT.compact_int continuous_subtypeVal)
  have hF : Integrable Ψ ν := ((integrable_const 1).add hF').congr he.symm
  have hg : Measurable (fun x : UnitInterval => (1-x.val)⁻¹) := by fun_prop
  constructor
  · constructor
    · rw [hmap, ae_map_iff Response.SAT.report_meas.aemeasurable
        (measurableSet_lt measurable_subtypeVal measurable_const)]
      filter_upwards [hp] with p h
      exact sub_pos.mp (update_inv_formula h p.2.property.1 p.2.property.2).1
    · rw [hmap]
      exact (integrable_map_measure hg.aestronglyMeasurable Response.SAT.report_meas.aemeasurable).2 hF
  have hB : (∫ x : UnitInterval,x.val ∂P.toMeasure) =
      Real.exp (-rate*(moment ρ 1)^2) := by
    have hb := armPrior_power hd ρ 1
    rw [pairMoment_formula] at hb
    simp only [sum_range_succ,sum_range_zero,zero_add,Nat.choose_zero_right,Nat.choose_self,
      Nat.cast_one,pow_zero,pow_one,one_mul,neg_one_mul] at hb
    have hc : lawMoment ρ 0 = 1 := moment_zero ρ
    have hs : lawMoment ρ 1 = moment ρ 1 := rfl
    rw [hc,one_pow,hs] at hb
    rw [show rate*(1+ -(moment ρ 1)^2-1) = -rate*(moment ρ 1)^2 by ring] at hb
    simpa [lawMoment,P] using hb
  unfold invMoment
  rw [hmap,integral_map Response.SAT.report_meas.aemeasurable hg.aestronglyMeasurable]
  change (∫ p, Ψ p ∂ν) = _
  rw [integral_congr_ae he]
  unfold F
  rw [integral_add (integrable_const _) hF', integral_const, probReal_univ, one_smul]
  unfold ν independent
  rw [integral_prod_mul (fun x : UnitInterval => invValue x-1) (fun x : UnitInterval => x.val),
      integral_sub hInv.1 (integrable_const _), integral_const, probReal_univ, one_smul,
      hInv.2,hB,pairInv_decomp hr]
  rw [sub_mul,one_mul,← Real.exp_add,
    show rate*(moment ρ 1 ^ 2+∑' j, moment ρ (j+2)^2)+(-rate*moment ρ 1^2) =
      rate*(∑' j,moment ρ (j+2)^2) by ring]
  ring


theorem half_inverse_budget :
    Regular Response.SATModel.half ∧ invMoment Response.SATModel.half = 2 := by
  let x : UnitInterval := ⟨1/2,by constructor <;> norm_num⟩
  have hm : Response.SATModel.half.toMeasure = Measure.dirac x := rfl
  rw [invMoment,hm,integral_dirac]
  constructor
  · unfold Regular
    rw [hm]
    constructor
    · have hx : x.val < 1 := by
        change (1/2:ℝ) < 1
        norm_num
      exact (ae_dirac_iff
        (measurableSet_lt measurable_subtypeVal measurable_const)).2 hx
    · exact integrable_dirac (by simp)
  · change (1-(1/2:ℝ))⁻¹ = 2
    norm_num

theorem orbit_regular {α : ℝ} (ha : 0 ≤ α) (n : ℕ) :
    Regular (Response.SATModel.orbit α n) := by
  induction n with
  | zero => exact half_inverse_budget.1
  | succ n ih =>
    exact (scalar_inverse_budget ih (by positivity : 0 ≤ 3*α/2)).1

/-- Common budget gate: bound the two exponentials in their correct
directions, then the next law has a certified inverse-moment ceiling. -/
theorem scalar_inverse_cap {ρ : Law} {rate E F cap : ℝ} (hr : Regular ρ)
    (hd : 0 ≤ rate)
    (he : Real.exp (rate*(∑' n, (moment ρ (n+2))^2)) ≤ E)
    (hf : F ≤ Real.exp (-rate*(moment ρ 1)^2))
    (hcap : 1+E-F ≤ cap) :
    Regular (Response.SAT.scalar rate ρ) ∧ invMoment (Response.SAT.scalar rate ρ) ≤ cap := by
  obtain ⟨hr', hh⟩ := scalar_inverse_budget hr hd
  exact ⟨hr',by linarith⟩

end Response.SATSign




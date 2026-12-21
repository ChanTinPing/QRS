module

public import SATEnergyActualSquaredKernel
@[expose] public section

/-! Connect the measured true derivative to the standalone exact .996
certificate. The final inequality is on the `h(x)=1/(1-x)` response
of the actual Poisson-child kernel itself, not just a polynomial proxy. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Finset Set Response.ER Response.SAT
namespace Response.SATModel.EnergyBridge

theorem witnessBracket_nonneg {t z : ℝ} (ht : t∈Set.Ico 0 1) (hz : z∈Set.Icc 0 1) :
    0≤witnessSquaredBracket t z := by
  exact add_nonneg (ordinaryDerivativeRead_range ht hz).1
    (mul_nonneg (by norm_num) (cubeDerivativeRead_range ht
      (warp_unit (by norm_num : 0<witnessQ) hz)).1)

theorem actualRelativeRead_bound {x : ℝ} (hx : x∈Set.Ico 0 1)
    (z : UnitInterval×(UnitInterval×UnitInterval)) :
    actualRelativeRead x z∈Set.Icc 0 (1/(1-x)*(1/(1-x)^2+1)) := by
  let t := x*z.1.val
  have ht0 : 0≤t := mul_nonneg hx.1 z.1.property.1
  have htx : t≤x := mul_le_of_le_one_right hx.1 z.1.property.2
  have ht : t∈Set.Ico 0 1 := ⟨ht0,htx.trans_lt hx.2⟩
  have hp : 0<1-x := sub_pos.mpr hx.2
  have hd : 1-x≤1-t := sub_le_sub_left htx _
  have hd' := hp.trans_le hd
  have hb : z.1.val^2/(1-t)≤1/(1-x) :=
    (div_le_div_of_nonneg_right (pow_le_one₀ z.1.property.1 z.1.property.2) hd'.le).trans
      (one_div_le_one_div_of_le hp hd)
  have ho := ordinaryDerivativeRead_range ht (actualArmScalar z.2).property
  have hc := cubeDerivativeRead_range ht (actualArmScalar z.2).property
  have ho' : ordinaryDerivativeRead t (actualArmScalar z.2).val≤1/(1-x)^2 :=
    ho.2.trans (one_div_le_one_div_of_le (sq_pos_of_pos hp) (pow_le_pow_left₀ hp.le hd 2))
  have ha := z.2.1.property
  have hC := (mul_le_of_le_one_right ha.1 hc.2).trans ha.2
  unfold actualRelativeRead actualSquaredBracket
  exact ⟨mul_nonneg (div_nonneg (sq_nonneg _) hd'.le)
    (add_nonneg ho.1 (mul_nonneg ha.1 hc.1)),mul_le_mul hb
    (add_le_add ho' hC) (add_nonneg ho.1 (mul_nonneg ha.1 hc.1)) (by positivity)⟩

theorem witnessScalarRead_bound {x : ℝ} (hx : x∈Set.Ico 0 1)
    (z : UnitInterval×UnitInterval) :
    witnessScalarRead x z.1.val z.2.val∈Set.Icc 0 (1/(1-x)*(1/(1-x)^2+1)) := by
  let t := x*z.1.val
  have ht0 : 0≤t := mul_nonneg hx.1 z.1.property.1
  have htx : t≤x := mul_le_of_le_one_right hx.1 z.1.property.2
  have ht : t∈Set.Ico 0 1 := ⟨ht0,htx.trans_lt hx.2⟩
  have hp : 0<1-x := sub_pos.mpr hx.2
  have hd : 1-x≤1-t := sub_le_sub_left htx _
  have hd' := hp.trans_le hd
  have hb : z.1.val^2/(1-t)≤1/(1-x) :=
    (div_le_div_of_nonneg_right (pow_le_one₀ z.1.property.1 z.1.property.2) hd'.le).trans
      (one_div_le_one_div_of_le hp hd)
  have ho := ordinaryDerivativeRead_range ht z.2.property
  have hc := cubeDerivativeRead_range ht (warp_unit (by norm_num : 0<witnessQ) z.2.property)
  have ho' : ordinaryDerivativeRead t z.2.val≤1/(1-x)^2 :=
    ho.2.trans (one_div_le_one_div_of_le (sq_pos_of_pos hp) (pow_le_pow_left₀ hp.le hd 2))
  change z.1.val^2/(1-t)*witnessSquaredBracket t z.2.val∈Set.Icc 0 _
  have h0 := witnessBracket_nonneg ht z.2.property
  refine ⟨mul_nonneg (div_nonneg (sq_nonneg _) hd'.le) h0,mul_le_mul hb ?_ h0 (by positivity)⟩
  exact add_le_add ho' (by
    exact (mul_le_of_le_one_right (by norm_num : (0:ℝ)≤308/1000) hc.2).trans (by norm_num))

theorem actualRelativeRead_compare (ρ : Law) {d x : ℝ} (hd : (640017/100000:ℝ)≤d)
    (hx : x∈Set.Ico 0 1) (h1 : (4291990799/10000000000:ℝ)≤moment ρ 1)
    (h2 : (2672612650/10000000000:ℝ)≤moment ρ 2)
    (h1' : moment ρ 1<1) (hRegular : Regular ρ) (hStationary : scalar d ρ=ρ) :
    (∫ z,actualRelativeRead x z ∂slopeSiblingLaw ρ d) ≤
      ∫ z : UnitInterval×UnitInterval,witnessScalarRead x z.1.val z.2.val ∂independent ρ ρ := by
  let A := armPrior d ρ
  let B := 1/(1-x)*(1/(1-x)^2+1)
  have hm : Measurable (actualRelativeRead x) := by
    unfold actualRelativeRead actualSquaredBracket ordinaryDerivativeRead cubeDerivativeRead
    have hV := (measurable_subtypeVal.comp actualArmScalar_measurable).comp
      (measurable_snd : Measurable (fun z : UnitInterval×(UnitInterval×UnitInterval) => z.2))
    fun_prop
  have hz : Measurable (fun z : UnitInterval×UnitInterval => witnessScalarRead x z.1.val z.2.val) := by
    unfold witnessScalarRead ordinaryDerivativeRead dilutedDerivativeRead warp warpDenom
    fun_prop
  have hi : Integrable (actualRelativeRead x) (ρ.toMeasure.prod (independent A A)) := by
    refine (integrable_const B).mono' hm.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (actualRelativeRead_bound hx z).1]
    exact (actualRelativeRead_bound hx z).2
  have hj : Integrable (fun z : UnitInterval×UnitInterval => witnessScalarRead x z.1.val z.2.val)
      (independent ρ ρ) := by
    refine (integrable_const B).mono' hz.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (witnessScalarRead_bound hx z).1]
    exact (witnessScalarRead_bound hx z).2
  unfold slopeSiblingLaw
  change (∫ z,actualRelativeRead x z ∂ρ.toMeasure.prod (independent A A)) ≤
    (∫ z : UnitInterval×UnitInterval,witnessScalarRead x z.1.val z.2.val ∂ρ.toMeasure.prod ρ.toMeasure)
  rw [integral_prod _ hi,integral_prod _ hj]
  apply integral_mono hi.integral_prod_left hj.integral_prod_left
  intro b
  have ht : x*b.val∈Set.Ico 0 1 :=
    ⟨mul_nonneg hx.1 b.property.1,(mul_le_of_le_one_right hx.1 b.property.2).trans_lt hx.2⟩
  change (∫ a,b.val^2/(1-x*b.val)*actualSquaredBracket (x*b.val) a ∂independent A A) ≤
    ∫ z : UnitInterval,b.val^2/(1-x*b.val)*witnessSquaredBracket (x*b.val) z.val ∂ρ.toMeasure
  rw [integral_const_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (actual_squared_bracket_bound ρ hd ht h1 h2 h1' hRegular.1 hStationary)
    (div_nonneg (sq_nonneg _) (sub_nonneg.mpr ht.2.le))

theorem actualSquaredPathStep_certified (ρ : Law) {d x : ℝ}
    (hp : ρ∈Response.SATModel.Field.Box)
    (hd : d∈Set.Icc (640017/100000:ℝ) (640018/100000))
    (hStat : scalar d ρ=ρ) (hx : x∈Set.Ico 0 1) :
    actualSquaredPathStep ρ d witnessWeight x ≤ (996/1000:ℝ)*witnessWeight x := by
  have hBudget : Regular ρ ∧ Response.SATModel.invMoment ρ≤5 := hp.2
  have h1 := jensenMomentBounds ρ hp 1 (by norm_num) (by norm_num)
  have h2 := jensenMomentBounds ρ hp 2 (by norm_num) (by norm_num)
  have hlo₁ : (4291990799/10000000000:ℝ)≤moment ρ 1 := by
    simpa [jensenLoR,jensenOrbitRow,Response.SATSign.orbitRows] using h1.1
  have hlo₂ : (2672612650/10000000000:ℝ)≤moment ρ 2 := by
    simpa [jensenLoR,jensenOrbitRow,Response.SATSign.orbitRows] using h2.1
  have hhi : moment ρ 1<1 := by
    exact h1.2.trans_lt (by norm_num [jensenHiR,jensenOrbitRow,Response.SATSign.orbitRows])
  have h := actualRelativeRead_compare ρ hd.1 hx hlo₁ hlo₂ hhi hBudget.1 hStat
  have hPos : 0≤∫ z : UnitInterval×UnitInterval,
      witnessScalarRead x z.1.val z.2.val ∂independent ρ ρ :=
    integral_nonneg (fun z => (witnessScalarRead_bound hx z).1)
  have hM : 0≤2*d*(1-x) := mul_nonneg (by linarith only [hd.1]) (sub_nonneg.mpr hx.2.le)
  have hD : 2*d*(1-x)≤(12801/1000:ℝ)*(1-x) :=
    mul_le_mul_of_nonneg_right (by linarith only [hd.2]) (sub_nonneg.mpr hx.2.le)
  have hB := ((mul_le_mul_of_nonneg_left h hM).trans
    (mul_le_mul_of_nonneg_right hD hPos)).trans (witnessScalarRead_certified ρ hp hBudget hx)
  rw [← actual_relative_step_eq ρ d hx hBudget.1] at hB
  change actualSquaredPathStep ρ d witnessWeight x ≤ (996/1000:ℝ)*(1-x)⁻¹
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ (sub_pos.mpr hx.2)).mpr (by
    simpa only [mul_comm (actualSquaredPathStep ρ d witnessWeight x) (1-x)] using hB)

theorem boundarySquaredPathStep_certified {x : ℝ} (hx : x∈Set.Ico 0 1) :
    actualSquaredPathStep Response.SATModel.Boundary.prior Response.SATModel.Boundary.rate witnessWeight x ≤
      (996/1000:ℝ)*witnessWeight x := by
  have hd := Response.SATModel.Boundary.rate_mem
  unfold Response.SATModel.Field.Rates Response.SATModel.Field.lo Response.SATModel.Field.hi
    Response.SATModel.Field.lower Response.SATModel.Field.upper at hd
  exact actualSquaredPathStep_certified _ Response.SATModel.Boundary.in_box
    ⟨by linarith only [hd.1],by linarith only [hd.2]⟩ Response.SATModel.Boundary.stationary hx

#print axioms actualSquaredPathStep_certified
#print axioms boundarySquaredPathStep_certified
end Response.SATModel.EnergyBridge
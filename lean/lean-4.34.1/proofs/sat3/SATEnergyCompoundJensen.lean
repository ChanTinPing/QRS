module

public import SATEnergyScalarPoissonBias
public import SATEnergyJensenDilution
@[expose] public section

/-!
# Jensen on the actual independently diluted product

For each possible remaining odds R, the seed product A has its own
size-biased law. One common independent complementary law restores
A, and the inequality after averaging is exactly the simplified
single-scale estimate. No independence between A and the resulting
orientation field is assumed.
-/
noncomputable section
open scoped Topology ENNReal
open MeasureTheory Response.ER Response.SATModel Response.SAT Real
namespace Response.SATModel.EnergyBridge

theorem scalarWeightTilt_read (P : Law) (f : UnitInterval → ℝ) (hf : Continuous f) (h0 : ∀ x,0≤f x)
    (hp : 0<scalarWeightMean P f) (g : UnitInterval → ℝ) :
    (∫ x,g x ∂(scalarWeightTilt P f hf h0 hp).toMeasure) =
      (∫ x,f x*g x ∂P.toMeasure)/scalarWeightMean P f := by
  change (∫ x : UnitInterval,g x ∂P.toMeasure.withDensity
    (fun x => ENNReal.ofReal (f x/scalarWeightMean P f))) = _
  have hm : Measurable (fun x => ENNReal.ofReal (f x/scalarWeightMean P f)) :=
    (hf.div_const _).measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_div]
  apply integral_congr_ae
  exact .of_forall (fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg (h0 x) hp.le),smul_eq_mul,div_mul_eq_mul_div])

def inverseCubeRead (c : ℝ) (x : UnitInterval) : ℝ := 1/(1+c*x.val)^3

theorem inverseCubeRead_continuous {c : ℝ} (hc : 0≤c) : Continuous (inverseCubeRead c) := by
  have hv : Continuous (fun x : UnitInterval => x.val) := continuous_subtypeVal
  have hf : Continuous (fun x : UnitInterval => 1+c*x.val) :=
    continuous_const.add (continuous_const.mul hv)
  have hd : Continuous (fun x : UnitInterval => (1+c*x.val)^3) := hf.pow 3
  have hn (x : UnitInterval) : (1+c*x.val)^3 ≠ 0 := pow_ne_zero 3
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc x.property.1)).ne'
  have h1 : Continuous (fun _ : UnitInterval => (1 : ℝ)) := continuous_const
  exact h1.div hd hn

theorem productJensen_dilution (P Z : Law) {c q : ℝ} (hc : 0≤c) (hq : 0<q)
    (hz : moment Z 1 ≤ q) :
    (∫ x,inverseCubeRead c x ∂P.toMeasure) ≤
      ∫ x,inverseCubeRead (c/q) x ∂(pushScalar mult_cont P Z).toMeasure := by
  have hcq : 0≤c/q := div_nonneg hc hq.le
  let F := fun p : UnitInterval × UnitInterval => inverseCubeRead (c/q) (Response.SAT.mult p.1 p.2)
  have hF : Integrable F (P.toMeasure.prod Z.toMeasure) :=
    compact_int ((inverseCubeRead_continuous hcq).comp mult_cont)
  have hfi : Integrable (fun a : UnitInterval => ∫ z,F (a,z) ∂Z.toMeasure) P.toMeasure :=
    hF.integral_prod_left
  have hP := (compact_int (inverseCubeRead_continuous hc) : Integrable (inverseCubeRead c) P.toMeasure)
  have he (a : UnitInterval) : inverseCubeRead c a ≤ ∫ z,F (a,z) ∂Z.toMeasure := by
    have hz' : (∫ z : UnitInterval,z.val ∂Z.toMeasure) ≤ q :=
      (scalarWeightMean_value Z).trans_le hz
    have h := inverseCube_dilated_mean Z.toMeasure Subtype.val measurable_subtypeVal
      (fun x : UnitInterval => x.property) (mul_nonneg hc a.property.1) hq hz'
    have hE : (fun z : UnitInterval => 1/(1+c*a.val/q*z.val)^3) = fun z => F (a,z) := by
      funext z
      unfold F inverseCubeRead
      change 1/(1+c*a.val/q*z.val)^3 = 1/(1+c/q*(a.val*z.val))^3
      field_simp [hq.ne']
    rwa [hE] at h
  calc
    _ ≤ ∫ a,∫ z,F (a,z) ∂Z.toMeasure ∂P.toMeasure := integral_mono hP hfi he
    _ = ∫ a,F a ∂P.toMeasure.prod Z.toMeasure := (integral_prod F hF).symm
    _ = _ := by
      change _ = ∫ x,inverseCubeRead (c/q) x ∂(independent P Z).map (Function.uncurry Response.SAT.mult)
      rw [integral_map mult_cont.measurable.aemeasurable
        (inverseCubeRead_continuous hcq).aestronglyMeasurable]
      rfl

theorem compoundSizeBias_Jensen (P : Law) {d c q : ℝ}
    (hd : 0≤d) (hc : 0≤c) (hq : 0<q) (hp : 0<moment P 1) (hp' : moment P 1<1)
    (hZ : moment (compoundFactorLaw (d*(1-moment P 1)) (scalarComplementBias P hp')) 1 ≤ q) :
    let A := compoundFactorLaw d P
    (∫ a,a.val*inverseCubeRead c a ∂A.toMeasure) ≤
      moment A 1*(∫ a,inverseCubeRead (c/q) a ∂A.toMeasure) := by
  let A := compoundFactorLaw d P
  let Z := compoundFactorLaw (d*(1-moment P 1)) (scalarComplementBias P hp')
  have hA : 0<moment A 1 := by unfold A; rw [compoundFactor_moment hd]; positivity
  have hγ := productJensen_dilution (scalarSizeBias A hA) Z hc hq hZ
  have hAZ : A = pushScalar mult_cont (scalarSizeBias A hA) Z := complementary_compound_product hd P hp hp'
  rw [← hAZ] at hγ
  have he : (∫ x,inverseCubeRead c x ∂(scalarSizeBias A hA).toMeasure) =
      (∫ a : UnitInterval,a.val*inverseCubeRead c a ∂A.toMeasure)/moment A 1 := by
    rw [scalarSizeBias,scalarWeightTilt_read,scalarWeightMean_value]
  rw [he] at hγ
  change _ ≤ moment A 1*(∫ a,inverseCubeRead (c/q) a ∂A.toMeasure)
  exact ((div_le_iff₀ hA).mp hγ).trans_eq (mul_comm _ _)

#print axioms productJensen_dilution
#print axioms compoundSizeBias_Jensen
end Response.SATModel.EnergyBridge

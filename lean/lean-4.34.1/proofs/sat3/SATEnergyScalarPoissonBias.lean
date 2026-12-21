module

public import SATEnergyCompoundFactor
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
@[expose] public section

/-!
# Exact size-bias identity for compound Poisson factor laws

The normalized tilted product is again a compound law with its
actual factor-weighted mark law. Its independent complementary
product restores the original law exactly. This removes any need to
assume independence of the physical product and the orientation field.
-/
noncomputable section
open scoped Topology ENNReal
open MeasureTheory Response.ER Response.SATModel Response.SAT Real
namespace Response.SATModel.EnergyBridge

def scalarWeightMean (P : Law) (f : UnitInterval → ℝ) := ∫ x,f x ∂P.toMeasure

def scalarWeightTilt (P : Law) (f : UnitInterval → ℝ) (hf : Continuous f) (h0 : ∀ x,0≤f x)
    (hp : 0<scalarWeightMean P f) : Law := by
  refine ⟨P.toMeasure.withDensity (fun x => ENNReal.ofReal (f x/scalarWeightMean P f)),⟨?_⟩⟩
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (Response.SAT.compact_int (hf.div_const _))
      (.of_forall fun x => div_nonneg (h0 x) hp.le)]
  rw [integral_div]
  change ENNReal.ofReal (scalarWeightMean P f/scalarWeightMean P f) = 1
  rw [div_self hp.ne',ENNReal.ofReal_one]

theorem scalarWeightTilt_moment (P : Law) (f : UnitInterval → ℝ) (hf : Continuous f) (h0 : ∀ x,0≤f x)
    (hp : 0<scalarWeightMean P f) (j : ℕ) :
    moment (scalarWeightTilt P f hf h0 hp) j =
      (∫ x,f x*x.val^j ∂P.toMeasure)/scalarWeightMean P f := by
  unfold moment
  change (∫ x : UnitInterval,x.val^j ∂P.toMeasure.withDensity
    (fun x => ENNReal.ofReal (f x/scalarWeightMean P f))) = _
  have hm : Measurable (fun x => ENNReal.ofReal (f x/scalarWeightMean P f)) :=
    (hf.div_const _).measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_div]
  apply integral_congr_ae
  exact .of_forall (fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg (h0 x) hp.le),smul_eq_mul,div_mul_eq_mul_div])

theorem scalarWeightMean_value (P : Law) :
    scalarWeightMean P Subtype.val = moment P 1 := by simp [scalarWeightMean,moment]

theorem scalarWeightMean_complement (P : Law) :
    scalarWeightMean P (fun x => 1-x.val) = 1-moment P 1 := by
  unfold scalarWeightMean
  rw [integral_sub (integrable_const _) (Response.SAT.compact_int continuous_subtypeVal)]
  have hh := scalarWeightMean_value P
  change (∫ x : UnitInterval,x.val ∂P.toMeasure) = moment P 1 at hh
  rw [hh]
  simp

def scalarSizeBias (P : Law) (hp : 0<moment P 1) : Law :=
  scalarWeightTilt P Subtype.val continuous_subtypeVal (fun x => x.property.1)
    (by rwa [scalarWeightMean_value])

def scalarComplementBias (P : Law) (hp : moment P 1<1) : Law :=
  scalarWeightTilt P (fun x => 1-x.val) (continuous_const.sub continuous_subtypeVal)
    (fun x => sub_nonneg.mpr x.property.2) (by rwa [scalarWeightMean_complement,sub_pos])

theorem scalarSizeBias_moment (P : Law) (hp : 0<moment P 1) (j : ℕ) :
    moment (scalarSizeBias P hp) j = moment P (j+1)/moment P 1 := by
  rw [scalarSizeBias,scalarWeightTilt_moment,scalarWeightMean_value]
  apply congrArg (fun x : ℝ => x/moment P 1)
  unfold moment
  exact integral_congr_ae (.of_forall (fun x => by dsimp only; rw [pow_succ,mul_comm]))

theorem scalarComplementBias_moment (P : Law) (hp : moment P 1<1) (j : ℕ) :
    moment (scalarComplementBias P hp) j = (moment P j-moment P (j+1))/(1-moment P 1) := by
  rw [scalarComplementBias,scalarWeightTilt_moment,scalarWeightMean_complement]
  have h (x : UnitInterval) : (1-x.val)*x.val^j = x.val^j-x.val^(j+1) := by rw [pow_succ]; ring
  simp_rw [h]
  unfold moment
  have hj : Integrable (fun x : UnitInterval => x.val^j) P.toMeasure :=
    Response.SAT.compact_int (continuous_subtypeVal.pow j)
  have hj' : Integrable (fun x : UnitInterval => x.val^(j+1)) P.toMeasure :=
    Response.SAT.compact_int (continuous_subtypeVal.pow (j+1))
  rw [integral_sub hj hj']

theorem sizeBias_compoundFactor {d : ℝ} (hd : 0≤d) (P : Law) (hp : 0<moment P 1) :
    scalarSizeBias (compoundFactorLaw d P) (by rw [compoundFactor_moment hd]; positivity) =
      compoundFactorLaw (d*moment P 1) (scalarSizeBias P hp) := by
  apply Response.SATModel.moment_ext
  intro j
  rw [scalarSizeBias_moment,compoundFactor_moment hd,compoundFactor_moment hd,
    compoundFactor_moment (mul_nonneg hd hp.le),scalarSizeBias_moment,← Real.exp_sub]
  congr 1
  field_simp [hp.ne']
  ring

theorem complementary_compound_product {d : ℝ} (hd : 0≤d) (P : Law)
    (hp : 0<moment P 1) (hp' : moment P 1<1) :
    compoundFactorLaw d P =
      pushScalar mult_cont
        (scalarSizeBias (compoundFactorLaw d P) (by rw [compoundFactor_moment hd]; positivity))
        (compoundFactorLaw (d*(1-moment P 1)) (scalarComplementBias P hp')) := by
  rw [sizeBias_compoundFactor hd P hp]
  apply compoundFactor_add_intensity hd (mul_nonneg hd hp.le) (mul_nonneg hd (sub_nonneg.mpr hp'.le))
  intro j
  rw [scalarSizeBias_moment,scalarComplementBias_moment]
  field_simp [hp.ne',ne_of_gt (sub_pos.mpr hp')]
  ring

theorem complementary_compound_first {d : ℝ} (hd : 0≤d) (P : Law)
    (hp' : moment P 1<1) :
    moment (compoundFactorLaw (d*(1-moment P 1)) (scalarComplementBias P hp')) 1 =
      Real.exp (-d*(1-2*moment P 1+moment P 2)) := by
  rw [compoundFactor_moment (mul_nonneg hd (sub_nonneg.mpr hp'.le)),scalarComplementBias_moment]
  congr 1
  norm_num
  field_simp [ne_of_gt (sub_pos.mpr hp')]
  ring

#print axioms scalarWeightTilt_moment
#print axioms complementary_compound_product
#print axioms complementary_compound_first
end Response.SATModel.EnergyBridge

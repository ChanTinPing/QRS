module

public import SATDotM30Actual
public import SATDotMixedPriorPriceCore
@[expose] public section

/-! Match the exact signed polynomial of the m30 chart to the same
certified old moment box, without constructing a second selected prior. -/
noncomputable section
namespace Response.SATSign.DotMoment
open MeasureTheory
open Response.ER (UnitInterval Law)
open Response.SAT NumericAxis

theorem m30_poly_same (x : UnitInterval) :
    physicalPoly SATDotMixedBand0.coefficients x = MixedPrior.poly (0 : Fin 7) x := by
  unfold physicalPoly MixedPrior.poly
  change (∑ i : Fin 19, (SATDotMixedBand0.coefficients[i].2:ℝ)/10^12 *
      x.val^SATDotMixedBand0.coefficients[i].1) = _
  apply Finset.sum_congr rfl
  intro i _
  fin_cases i <;> rfl

theorem actual_m30_on_box {ρ : Law} {ν : ChannelLaw} {d : ℝ}
    (hr : Regular ρ) (hb : ρ ∈ Response.SATModel.Field.Box)
    (hc : Calibrated ρ ν) (hd : 0<d) (hd' : 2*d≤12.80036)
    (hκ : 0.74≤physicalKappa d ν) (hm : mixed ν 2 0≤0.393) :
    mixed ν 3 0<0.3801 := by
  refine actual_m30_of_prior hr hc hd hd' hκ (scalar_price_chord hb) ?_ hm
  simp_rw [m30_poly_same]
  simpa only [Int.cast_neg, Int.cast_ofNat] using MixedPrior.m30_poly_mean_on_box hb

#print axioms m30_poly_same
#print axioms actual_m30_on_box
end Response.SATSign.DotMoment

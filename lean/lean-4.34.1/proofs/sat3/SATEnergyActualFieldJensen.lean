module

public import SATEnergyCompoundJensen
public import SATEnergyPairedDerivative
public import SATEnergyDilutedCumulative
@[expose] public section

/-!
# One real arm dilution on the actual SAT field

At a fixed opposite arm D>0, the field V writes its odds as
A*(1-D)/D. The weighted genuine Poisson factor average thereby
matches the compound Jensen term, with no independence between A
and V. This is the reduction before integrating the remaining arm
and bounding its moments.
-/
noncomputable section
open MeasureTheory Response.SAT Response.SATModel Response.ER Set
namespace Response.SATModel.EnergyBridge

theorem actualField_read (a : UnitInterval) {D t q : ℝ} (hD : D∈Ioc 0 1)
    (ht₁ : t≤1) (hq : 0<q) :
    inverseCubeRead (((1-t)*((1-D)/D))/q) a =
      ((1-warp q (fieldV a.val D))/(1-t*warp q (fieldV a.val D)))^3 := by
  have hA := a.property
  have hden : 0 < D+a.val*(1-D) :=
    add_pos_of_pos_of_nonneg hD.1 (mul_nonneg hA.1 (sub_nonneg.mpr hD.2))
  have k (x : ℝ) : 1-(1-q)*(1-x)=q*(1-x)+x := by ring
  have hW : fieldW a.val D=D+a.val*(1-D) := by unfold fieldW; ring
  have hV : fieldV a.val D = a.val*(1-D)/(D+a.val*(1-D)) := by
    unfold fieldV
    rw [hW,mul_comm]
  let u := a.val*(1-D)
  have hu : 0≤u := mul_nonneg hA.1 (sub_nonneg.mpr hD.2)
  have hd2 : q*D+u>0 := add_pos_of_pos_of_nonneg (mul_pos hq hD.1) hu
  have hK : q*D+(1-t)*u>0 :=
    add_pos_of_pos_of_nonneg (mul_pos hq hD.1) (mul_nonneg (sub_nonneg.mpr ht₁) hu)
  have he : warp q (fieldV a.val D) = u/(q*D+u) := by
    unfold warp warpDenom
    rw [k,hV]
    change (u/(D+u))/(q*(1-u/(D+u))+u/(D+u))=_
    have hS : q*(1-u/(D+u))+u/(D+u)=(q*D+u)/(D+u) := by
      have hD' : (D+u)≠0 := hden.ne'
      field_simp [hD']
      ring
    rw [hS]
    have hD' : (D+u)≠0 := hden.ne'
    field_simp [hD',hd2.ne']
  have hm : 1+((1-t)*((1-D)/D))/q*a.val = (q*D+(1-t)*u)/(q*D) := by
    unfold u
    field_simp [hD.1.ne',hq.ne']
  have hn : 1-u/(q*D+u) = (q*D)/(q*D+u) := by
    field_simp [hd2.ne']
    ring
  have hp : 1-t*(u/(q*D+u)) = (q*D+(1-t)*u)/(q*D+u) := by
    field_simp [hd2.ne']
    ring
  unfold inverseCubeRead
  rw [one_div,← inv_pow,hm,he,hn,hp,inv_div]
  congr 1
  field_simp [hK.ne',hd2.ne']

theorem fieldV_ARM_Jensen (P : Law) {d D x q : ℝ} (hd : 0≤d) (hD : D∈Ioc 0 1)
    (hx : x∈Icc 0 1) (hq : 0<q) (hp : 0<moment P 1) (hp' : moment P 1<1)
    (hZ : moment (compoundFactorLaw (d*(1-moment P 1)) (scalarComplementBias P hp')) 1 ≤ q) :
    let A := compoundFactorLaw d P
    (∫ a : UnitInterval,a.val*((1-fieldV a.val D)/(1-x*fieldV a.val D))^3 ∂A.toMeasure) ≤
      moment A 1*(∫ a : UnitInterval,
        ((1-warp q (fieldV a.val D))/(1-x*warp q (fieldV a.val D)))^3 ∂A.toMeasure) := by
  have hc : 0≤(1-x)*((1-D)/D) :=
    mul_nonneg (sub_nonneg.mpr hx.2) (div_nonneg (sub_nonneg.mpr hD.2) hD.1.le)
  have h := compoundSizeBias_Jensen P hd hc hq hp hp' hZ
  have h1 (a : UnitInterval) :
      inverseCubeRead ((1-x)*((1-D)/D)) a =
      ((1-fieldV a.val D)/(1-x*fieldV a.val D))^3 := by
    have h := actualField_read a hD hx.2 zero_lt_one
    simpa only [div_one,warp,warpDenom,sub_self,zero_mul,sub_zero] using h
  simpa only [h1,actualField_read _ hD hx.2 hq] using h

#print axioms actualField_read
#print axioms fieldV_ARM_Jensen
end Response.SATModel.EnergyBridge

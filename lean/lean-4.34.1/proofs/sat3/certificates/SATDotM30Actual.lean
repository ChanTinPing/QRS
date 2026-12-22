module

public import SATDotM30Energy
public import SATDotMixedDual
public import SATDotMixedBand0Final
public import Mathlib.Tactic.FinCases
@[expose] public section

/-! The single physical mixed-price cap still used by the shorter exact
middle-band proof. The selected-prior numerical mean is a separate input. -/
noncomputable section
namespace Response.SATSign.DotMoment
open MeasureTheory Finset Real
open Response.ER (UnitInterval Law)
open Response.SAT NumericAxis

private def m30Cross (u : Input) : ℝ :=
  atomMoment (M30Energy.atom 0) (M30Energy.mass 0) (kernel u)
private def m30Poly : UnitInterval → ℝ := physicalPoly SATDotMixedBand0.coefficients

private theorem m30_cross_eq (u : Input) :
    physicalCross SATDotMixedBand0.atoms u = m30Cross u := by
  unfold physicalCross m30Cross atomMoment
  change (∑ i : Fin 16, oldPart SATDotMixedBand0.atoms[i] u.1.val *
    postPart SATDotMixedBand0.atoms[i] u.2.val) =
      ∑ i : Fin 16, M30Energy.mass 0 i*kernel u (M30Energy.atom 0 i)
  apply sum_congr rfl
  intro i _
  have hO : SATDotMixedBand0.atoms[i].old = ((M30Energy.row 0 i).1:ℤ) := by
    fin_cases i <;> rfl
  have hP : SATDotMixedBand0.atoms[i].post = ((M30Energy.row 0 i).2.1:ℤ) := by
    fin_cases i <;> rfl
  have hW : SATDotMixedBand0.atoms[i].weight = ((M30Energy.row 0 i).2.2:ℤ) := by
    fin_cases i <;> rfl
  simp only [oldPart,postPart,coordQ,coeffU,kernel,rootPrice,M30Energy.mass,M30Energy.atom,
    stay,avoid,hO,hP,hW,Int.cast_natCast,div_eq_mul_inv,mul_inv]
  ring

private theorem m30_cross_int (ν : ChannelLaw) : Integrable m30Cross ν.toMeasure := by
  unfold m30Cross atomMoment
  exact integrable_finsetSum _ fun j _ =>
    (kernel_integrable_probe ν (M30Energy.atom_lt 0 j)).const_mul _

private theorem m30_poly_cont : Continuous m30Poly := by
  unfold m30Poly physicalPoly
  exact continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_subtypeVal.pow _)

/-- The currently needed true m₃,₀ bound after the exact old-prior mean
and rate/price caps; the arithmetic chart has no assumed posterior law. -/
theorem actual_m30_of_prior {ρ : Law} {ν : ChannelLaw} {d : ℝ}
    (hr : Regular ρ) (hc : Calibrated ρ ν) (hd : 0<d) (hd' : 2*d≤12.80036)
    (hκ : 0.74≤physicalKappa d ν) (hV : priorHalf ρ≤0.1272821)
    (hMean : (∫ x, physicalPoly SATDotMixedBand0.coefficients x ∂ρ.toMeasure)≤
      (-520808257412762835355:ℝ)/10^22)
    (hm : mixed ν 2 0≤0.393) :
    mixed ν 3 0<0.3801 := by
  obtain ⟨ℓ,hℓ,hL,h⟩ := SATDotMixedBand0.physical
  have H (u : Input) :
      u.2.val^3 + (-0.8205049585)*u.2.val^2 - 2*0.7885992758*m30Cross u ≤
        m30Poly u.1+(u.2.val-u.1.val)*ℓ u.1+0.000147496 := by
    have hh := h u
    rw [m30_cross_eq] at hh
    change u.2.val^3*u.1.val^0+slopeB (-8205049585)*u.2.val^2 -
      2*slopeB 7885992758*m30Cross u ≤ m30Poly u.1+(u.2.val-u.1.val)*ℓ u.1+errorE 147496 at hh
    norm_num [slopeB,errorE] at hh
    linarith only [hh]
  have hG := M30Energy.actual_cross_bound 0 hr hc
  have hG' : 2*(∫ x,m30Cross x ∂ν.toMeasure) ≤
      gramDiagonal ν+0.069477494634729347 := by
    have hval : ((M30Energy.budget 0:ℤ):ℝ)/10^18=0.069477494634729347 := by
      norm_num [M30Energy.budget]
    simpa only [m30Cross,hval] using hG
  have Hb : (-0.8205049585:ℝ)*(mixed ν 2 0-0.393)≥0 :=
    mul_nonneg_of_nonpos_of_nonpos (by norm_num) (sub_nonpos.mpr hm)
  have hc' : Continuous (fun u : Input=>u.2.val^3 + (-0.8205049585)*u.2.val^2) := by fun_prop
  have hh := actual_payoff_of_dual hr hc hd (by norm_num : (0:ℝ)≤0.7885992758) hκ hV
       hG' (m30_cross_int ν) hc' m30_poly_cont hℓ hL H
  have he :
      (∫ u : Input,u.2.val^3+(-0.8205049585)*u.2.val^2 ∂ν.toMeasure) =
        mixed ν 3 0+(-0.8205049585)*mixed ν 2 0 := by
    rw [integral_add (compact_int (by fun_prop)) (compact_int (by fun_prop)),
        integral_const_mul]
    simp only [mixed,mono,pow_zero,mul_one]
  rw [he] at hh
  have hk' : (0.74:ℝ)/12.80036≤0.74/(2*d) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hd'
  change (∫ x,m30Poly x ∂ρ.toMeasure)≤_ at hMean
  linarith only [hh,Hb,hMean,hk']

#print axioms m30_cross_eq
#print axioms actual_m30_of_prior
end Response.SATSign.DotMoment

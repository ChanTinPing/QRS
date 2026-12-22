module

public import SATDotPureRecovered05Final
public import SATDotPureKappaBridge
@[expose] public section
noncomputable section
namespace Response.SATSign.DotMoment.PureComparison
open Response.SAT
open NumericAxis
set_option maxHeartbeats 0
set_option maxRecDepth 12000

theorem actual_m5_on_box {P : Response.ER.Law} {ν : ChannelLaw} {rate : ℝ}
    (hp : P ∈ SATModel.Field.Box) (regular : Regular P)
    (rate_pos : 0 < rate) (rate_hi : 2*rate ≤ 12.80036)
    (hcal : Calibrated P ν) (hκ : 0.74≤physicalKappa rate ν)
    : mixed ν 5 0 < 0.361 := by
  have hGrid := SATDotPureRecovered05.physical
  have P : SATDotPureRecovered05.atoms=chartAtoms 0 := by rfl
  have K : SATDotPureRecovered05.coefficients=chartTerms 0 := by rfl
  have z : SATDotPureRecovered05.z=chartParam 0 := by rfl
  rw [P,K,z] at hGrid
  have hBaseUnits : PurePrice.baseUnits (0 : Fin 3) = 0 := by decide +kernel
  have hBase : PurePrice.base 0 ≤ mixed ν 2 0 := by
    simpa only [PurePrice.base, hBaseUnits, Int.cast_zero, zero_div] using moment_two_nn ν
  have h := cap_of_whole_on_box 0 hp regular rate_pos rate_hi hcal hκ hBase hGrid
  have hCapUnits : PurePrice.capUnits (0 : Fin 3) = 3610 := by decide +kernel
  rw [PurePrice.cap, hCapUnits] at h
  change mixed ν 5 0 < _ at h
  norm_num at h ⊢
  exact h

#print axioms actual_m5_on_box
end Response.SATSign.DotMoment.PureComparison

module

public import SATDotM30Selected
public import SATDotJointCompactSelected
public import SATDotPureRecovered05Claim
public import Response.SATModel.Boundary
@[expose] public section

/-! Three actual middle inputs on the original common selected prior.
This very small entry uses, and does not reconstruct, the strict
physical certificate for each input. -/
noncomputable section
namespace Response.SATSign.DotMoment
open Response.SAT Finset
open Response.SATModel.Boundary (prior regular in_box rate rate_pos rate_mem)

private theorem actual_middle_rate_hi : 2*rate≤12.80036 := by
  have h := rate_mem.2
  change rate≤Response.SATModel.Field.hi at h
  norm_num [Response.SATModel.Field.hi,Response.SATModel.Field.upper] at h
  linarith only [h]

theorem selected_middle_inputs {ν : ChannelLaw}
    (hc : Calibrated prior ν) (hκ : 0.74≤physicalKappa rate ν) (hM : mixed ν 2 0≤0.393) :
    mixed ν 5 0<0.361 ∧ mixed ν 3 0<0.3801 ∧
      (∑ s∈range 96, ∑ t∈range 26,roundedBeta s t*jointDefect prior ν s t)≤0.047524 :=
  ⟨PureComparison.actual_m5_on_box in_box regular rate_pos actual_middle_rate_hi hc hκ,
   actual_m30_on_box regular in_box hc rate_pos actual_middle_rate_hi hκ hM,
   actual_joint_compact_on_box regular in_box hc rate_pos actual_middle_rate_hi hκ⟩

#print axioms selected_middle_inputs
end Response.SATSign.DotMoment

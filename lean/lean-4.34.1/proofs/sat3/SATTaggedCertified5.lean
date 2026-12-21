module

public import SATTaggedColumns5
public import SATTaggedBase
public import SATSelectedHighEnvelope
@[expose] public section

namespace Response.SATSign.Tagged.Packing.Profile5
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000

def fixture : Profile :=
  ⟨1024,1000000000000,100000,640017,144,10000000000000,cost,maxB,10000000000000000,
    170,price,U,V,K,A,B,C,knots.headD ⟨0,0,0,0,0,0,0,0⟩,knots.tail,cols⟩

theorem valid : fixture.valid = true := by decide +kernel

theorem accepted : Accepted fixture := by
  refine ⟨valid,assembled_cols,knot_checks,by decide +kernel,rfl,?_⟩
  change ((640017:ℕ):ℝ)/((100000:ℕ):ℝ) ≤ Response.SATModel.Boundary.rate
  exact le_trans (by norm_num : ((640017:ℕ):ℝ)/((100000:ℕ):ℝ) ≤ (6.40017:ℝ))
    selected_warning_rate_bounds.1

#print axioms accepted
end Response.SATSign.Tagged.Packing.Profile5
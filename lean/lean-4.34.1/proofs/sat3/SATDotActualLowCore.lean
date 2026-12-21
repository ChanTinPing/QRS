module

public import SATDotSchur2SparseFinal
public import SATDotSchurOverall
public import SATMidSpectrum
@[expose] public section

/-! Extract precisely the low score declarations at 81edd9363016c39b889253bb64144a2f18fab4cb.
No old six-probe enclosure or late mesh is needed by these proof terms. -/
noncomputable section
namespace Response.SATSign.Middle
open Response.SAT
open SATModel.Boundary (rate)
local notation "P" => SATModel.Boundary.prior
variable {ν : ChannelLaw}

theorem low_score_of_tests (a : Test₂) (b : Test₃) (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) (hM : mixed ν 2 0 ≤ 0.315) :
    score rate ν ≤ 0 := by
  by_cases he : ν = End.blind P
  · rw [he,End.blind_zero]
  exact (selected_null_score_of_count_energy_bound hcal hfix hM he
    (ρ := 0.9999) (by norm_num) (by norm_num) (cost_bound a b hcal)).le

theorem actual_low_score {ν : ChannelLaw}
    (hc : Calibrated SATModel.Boundary.prior ν)
    (hf : ν=transform SATModel.Boundary.rate ν)
    (hl : mixed ν 2 0≤0.315) :
    score SATModel.Boundary.rate ν≤0 :=
  low_score_of_tests Response.SATSign.DotSparse2.actual_test dotTest₃ hc hf hl

#print axioms actual_low_score

end Response.SATSign.Middle

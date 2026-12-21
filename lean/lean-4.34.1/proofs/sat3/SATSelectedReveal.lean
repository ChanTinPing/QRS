module

public import Response.SAT.GCertifiedGrid
public import Response.SAT.AtZero
public import SATGapRigidity
@[expose] public section

/-! The certified price grid gives a strict score sign away from full
revelation on the selected-zero branch with large second moment and low price. -/

noncomputable section
namespace Response.SAT.SelectedReveal
open SATModel.Boundary (rate chosen in_box regular rate_pos second_pos)
local notation "selectedPrior" => SATModel.Boundary.prior

/-- Substitute the certified continuous pricing theorem into the full-end
comparison for the actual selected zero. -/
theorem selected_reveal_bound {ν : ChannelLaw} (hcal : Calibrated selectedPrior ν)
    (hfix : ν = transform rate ν) (hM : 0.368 ≤ mixed ν 2 0) (hk : Frame.kappa rate ν ≤ 0.74) :
    score rate ν ≤ -0.00012 * rate * gap (End.full selectedPrior) ν :=
  End.reveal_at_zero chosen (Frame.four_box in_box) hcal hfix hM (Frame.verified_prices hcal hk)

theorem selected_reveal_sign {ν : ChannelLaw} (hcal : Calibrated selectedPrior ν)
    (hfix : ν = transform rate ν) (hM : 0.368 ≤ mixed ν 2 0) (hk : Frame.kappa rate ν ≤ 0.74) :
    score rate ν ≤ 0 := by
  have hg := calibrated_gap_nonneg regular (End.full_cal selectedPrior) hcal second_pos
  exact (selected_reveal_bound hcal hfix hM hk).trans
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) rate_pos.le) hg)

theorem selected_reveal_strict {ν : ChannelLaw} (hcal : Calibrated selectedPrior ν)
    (hfix : ν = transform rate ν) (hM : 0.368 ≤ mixed ν 2 0) (hk : Frame.kappa rate ν ≤ 0.74)
    (hne : ν ≠ End.full selectedPrior) : score rate ν < 0 := by
  have hg := calibrated_gap_pos regular (End.full_cal selectedPrior) hcal second_pos (Ne.symm hne)
  exact (selected_reveal_bound hcal hfix hM hk).trans_lt
    (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) rate_pos) hg)

theorem selected_reveal_zero_iff {ν : ChannelLaw} (hcal : Calibrated selectedPrior ν)
    (hfix : ν = transform rate ν) (hM : 0.368 ≤ mixed ν 2 0) (hk : Frame.kappa rate ν ≤ 0.74) :
    score rate ν = 0 ↔ ν = End.full selectedPrior := by
  constructor
  · intro hs
    by_contra hne
    exact (ne_of_lt (selected_reveal_strict hcal hfix hM hk hne)) hs
  · rintro rfl
    exact End.full_zero chosen

end Response.SAT.SelectedReveal

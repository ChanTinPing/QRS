module

public import SATSelectedHighCuts
public import Response.SATSign.FaceHighAffine
public import SATWarningDirect
@[expose] public section

/-! The rounded high-price cut uses the checked integer warning rows at the selected prior. -/

noncomputable section
namespace Response.SATSign
open Finset Set
open Response.SAT
open SATModel.Boundary (rate rate_pos rate_mem regular stationary in_box)
local notation "selectedPrior" => SATModel.Boundary.prior

/-- In the rounded stationarity cut, the analytic row prices can be
replaced by three checked integer lower bounds and zero at later orders. The remaining apertures
are the outward rounding inputs of the particular box. -/
theorem selected_high_rounded_cut {ν : ChannelLaw} (hcal : Calibrated selectedPrior ν)
    (hfix : ν = transform rate ν)
    {HU μU l h p₀ : ℝ} (hH : 1-2*lawMoment selectedPrior 1 ≤ HU) (hμ : lawMoment selectedPrior 1 ≤ μU)
    (hl : 0 < l) (hI : mixed ν 2 0 ∈ Icc l h)
    (hp₀ : 0 ≤ p₀) (hpL : p₀ ≤ highBluePoissonHit rate ν 1)
    (J T : ℕ) (hT : T ≤ 25) (u v : ℕ → ℝ) (w : ℕ → ℕ → ℝ) (shift ε : ℕ → ℝ)
    (hu : ∀ j, highBlueR rate ν j 0 ≤ u j) (hv : ∀ j, highBlueTheta rate ν j ≤ v j)
    (hW₀ : ∀ j, w j 0 ≤ rate * (1-2*lawMoment selectedPrior 1) * highBluePsi (u j))
    (hW : ∀ j, ∀ t ∈ range T, w j (t+1) ≤ rate * Real.exp (-u j) * highBluePsi (v j) *
      ((Warning3.kUnits (t+1) : ℝ) / Warning3.rowScale))
    (hwn : ∀ j t, 0 ≤ w j t) (hε : ∀ j, 0 ≤ ε j)
    (hShift : ∀ j, warningShift selectedPrior T w j-ε j ≤ shift j ∧ shift j ≤ warningShift selectedPrior T w j) :
    let M := mixed ν 2 0
    let B := warningFiniteRow selectedPrior ν T w shift
    let m := (l+h)/2
    B 1+p₀*B 2/2+(∑ j ∈ range J, (B (j+2)^2-ε (j+2)^2)/HU)+
      m-μU+(M^2-m^2-(h-l)^2/4)/(2*m) ≤ 0 := by
  refine highBlue_stationary_roundedCut regular hcal rate_pos.le stationary
    (selected_weighted_star_second hcal hfix) selected_common_warning_mass_pos
    hH hμ hl hI hp₀ hpL J T u v w shift ε hu hv hW₀ ?_ hwn hε hShift
  intro j t ht
  have ht' := mem_range.mp ht
  exact (hW j t ht).trans (mul_le_mul_of_nonneg_left
    (Warning3.kUnits_verified rate_mem in_box (by omega) (by omega))
    (mul_nonneg (mul_nonneg rate_pos.le (Real.exp_nonneg _)) (highBluePsi_nonneg _)))

end Response.SATSign

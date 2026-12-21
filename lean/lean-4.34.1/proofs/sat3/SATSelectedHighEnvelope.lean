module

public import SATSelectedHighRounded
public import Response.SATSign.FaceHighScalar
@[expose] public section

/-! The selected scalar box supplies the analytic prices in the high-moment cut. -/

noncomputable section
namespace Response.SATSign
open Finset Set
open Response.SAT
open SATModel.Boundary (rate rate_pos rate_mem regular in_box)
local notation "P" => SATModel.Boundary.prior
local notation "rateLower" => (6.40017 : ℝ)
local notation "rateUpper" => (6.40018 : ℝ)
local notation "meanLower" => (0.4291990799 : ℝ)
local notation "meanUpper" => (0.4292 : ℝ)

theorem selected_warning_rate_bounds : rateLower ≤ rate ∧ rate ≤ rateUpper := by
  have hl := rate_mem.1
  have hu := rate_mem.2
  change SATModel.Field.lo ≤ rate at hl
  change rate ≤ SATModel.Field.hi at hu
  constructor
  · exact (show rateLower ≤ SATModel.Field.lo by
      norm_num [SATModel.Field.lo, SATModel.Field.lower]).trans hl
  · exact hu.trans (by norm_num [SATModel.Field.hi, SATModel.Field.upper])

theorem selected_warning_mean_bounds : meanLower ≤ lawMoment P 1 ∧ lawMoment P 1 ≤ meanUpper := by
  have hl := (SATModel.Field.Mesh.anchors in_box 0).1
  change (4291990799 : ℝ) ≤ 10^10 * lawMoment P 1 at hl
  have hu := (Frame.four_box in_box).first
  change lawMoment P 1 ≤ meanUpper at hu
  exact ⟨by linarith only [hl], hu⟩

theorem selected_warning_theta {ν : ChannelLaw} (hcal : Calibrated P ν) {j : ℕ} (hj : 0 < j) :
    highBlueTheta rate ν j ≤ 0.458 := by
  have hu := (SATModel.Field.Mesh.anchors in_box 1).2
  change 10^10 * lawMoment P 2 ≤ (2672628638 : ℝ) at hu
  have h2u : lawMoment P 2 ≤ 0.267263 := by linarith only [hu]
  have h2n : 0 ≤ lawMoment P 2 := (SATModel.moment_mem P 2).1
  refine (highBlueTheta_bound regular hcal rate_pos.le hj).trans ?_
  refine (mul_le_mul selected_warning_rate_bounds.2
    (pow_le_pow_left₀ h2n h2u 2) (sq_nonneg _) (by norm_num)).trans ?_
  norm_num

theorem selected_warning_upper_rate {ν : ChannelLaw} (hcal : Calibrated P ν)
    {l : ℝ} (hl : 0 ≤ l) (hM : l ≤ mixed ν 2 0) (j : ℕ) :
    highBlueR rate ν (j+1) 0 ≤ warningUpperRate rateUpper meanUpper l j :=
  warningUpperRate_bound rate_pos.le selected_warning_rate_bounds.2 hcal
    selected_warning_mean_bounds.2 hl rfl hM j

def selected_first_hit_floor (h : ℝ) : ℝ :=
  1 - Real.exp (-(rateLower * (meanLower^2-h^2)))

theorem selected_first_hit_floor_bound {ν : ChannelLaw} (hcal : Calibrated P ν)
    {h : ℝ} (hM₀ : 0 ≤ mixed ν 2 0) (hMh : mixed ν 2 0 ≤ h) (hh : h ≤ meanLower) :
    0 ≤ selected_first_hit_floor h ∧ selected_first_hit_floor h ≤ highBluePoissonHit rate ν 1 := by
  have hsq := pow_le_pow_left₀ (hM₀.trans hMh) hh 2
  have hx := sub_nonneg.mpr hsq
  have hr : 0 ≤ rateLower := by norm_num
  constructor
  · unfold selected_first_hit_floor
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr hx)))
  · exact warningLowerFirstHit hr selected_warning_rate_bounds.1 hcal (by norm_num)
      selected_warning_mean_bounds.1 rfl hM₀ hMh hx

/-- A selected-prior cut on an entire second-moment interval. The rate, first
moment, thinning intensity and first-hit price follow from the scalar box. -/
theorem selected_high_box_cut {ν : ChannelLaw} (hcal : Calibrated P ν)
    (hfix : ν = transform rate ν) {l h : ℝ} (hl : 0 < l)
    (hI : mixed ν 2 0 ∈ Icc l h) (hh : h ≤ meanLower) (J T : ℕ) (hT : T ≤ 25)
    (w : ℕ → ℕ → ℝ) (shift ε : ℕ → ℝ) (hwn : ∀ j t, 0 ≤ w j t)
    (hwz : ∀ t, w 0 t = 0)
    (hw₀ : ∀ j, w (j+1) 0 ≤ rateLower * (1-2*meanUpper) *
      highBluePsi (warningUpperRate rateUpper meanUpper l j))
    (hw : ∀ j t, t ∈ range T → w (j+1) (t+1) ≤
      rateLower * Real.exp (-(warningUpperRate rateUpper meanUpper l j)) * 0.802 *
        ((Warning3.kUnits (t+1) : ℝ) / Warning3.rowScale))
    (hε : ∀ j, 0 ≤ ε j)
    (hShift : ∀ j, warningShift P T w j-ε j ≤ shift j ∧ shift j ≤ warningShift P T w j) :
    let M := mixed ν 2 0
    let B := warningFiniteRow P ν T w shift
    let m := (l+h)/2
    B 1+selected_first_hit_floor h*B 2/2+
      (∑ j ∈ range J, (B (j+2)^2-ε (j+2)^2)/(1-2*meanLower))+
      m-meanUpper+(M^2-m^2-(h-l)^2/4)/(2*m) ≤ 0 := by
  let u (j : ℕ) : ℝ := match j with
    | 0 => highBlueR rate ν 0 0
    | j+1 => warningUpperRate rateUpper meanUpper l j
  let v (j : ℕ) : ℝ := match j with
    | 0 => highBlueTheta rate ν 0
    | _+1 => 0.458
  have hu (j : ℕ) : highBlueR rate ν j 0 ≤ u j := by
    cases j with
    | zero => rfl
    | succ j => exact selected_warning_upper_rate hcal hl.le hI.1 j
  have hv (j : ℕ) : highBlueTheta rate ν j ≤ v j := by
    cases j with
    | zero => rfl
    | succ j => exact selected_warning_theta hcal (Nat.succ_pos j)
  have hp := selected_first_hit_floor_bound hcal (hl.le.trans hI.1) hI.2 hh
  have hH : 1-2*lawMoment P 1 ≤ 1-2*meanLower := by
    linarith only [selected_warning_mean_bounds.1]
  have hψ : (0.802 : ℝ) ≤ highBluePsi 0.458 := by
    rw [show (0.802 : ℝ) = 802/1000 by norm_num]
    exact highBlue_psiTheta_floor (by norm_num)
  refine selected_high_rounded_cut hcal hfix hH selected_warning_mean_bounds.2
    hl hI hp.1 hp.2 J T hT u v w shift ε hu hv ?_ ?_ hwn hε hShift
  · intro j
    cases j with
    | zero =>
      rw [hwz]
      exact mul_nonneg (mul_nonneg rate_pos.le selected_common_warning_mass_pos.le)
        (highBluePsi_nonneg _)
    | succ j =>
      refine (hw₀ j).trans (mul_le_mul_of_nonneg_right ?_ (highBluePsi_nonneg _))
      have h : 1-2*meanUpper ≤ 1-2*lawMoment P 1 := by
        linarith only [selected_warning_mean_bounds.2]
      exact mul_le_mul selected_warning_rate_bounds.1 h (by norm_num) rate_pos.le
  · intro j t ht
    let K : ℝ := (Warning3.kUnits (t+1) : ℝ) / Warning3.rowScale
    cases j with
    | zero =>
      rw [hwz]
      have hK : 0 ≤ K := by
        by_contra! hK
        exact (not_lt_of_ge ((hwn 1 (t+1)).trans (hw 0 t ht)))
          (mul_neg_of_pos_of_neg (by positivity) hK)
      exact mul_nonneg (mul_nonneg (mul_nonneg rate_pos.le (Real.exp_nonneg _))
        (highBluePsi_nonneg _)) hK
    | succ j =>
      have hK : 0 ≤ K := by
        by_contra! hK
        exact (not_lt_of_ge ((hwn (j+1) (t+1)).trans (hw j t ht)))
          (mul_neg_of_pos_of_neg (by positivity) hK)
      refine (hw j t ht).trans (mul_le_mul_of_nonneg_right ?_ hK)
      exact mul_le_mul (mul_le_mul_of_nonneg_right selected_warning_rate_bounds.1 (Real.exp_nonneg _))
        hψ (by norm_num) (mul_nonneg rate_pos.le (Real.exp_nonneg _))

end Response.SATSign

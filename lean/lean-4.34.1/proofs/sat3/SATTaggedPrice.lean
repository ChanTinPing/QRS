module

public import SATTaggedResidual
public import SATTaggedCloud
public import SATTaggedMean
public import SATTaggedAmount
public import Response.SATSign.FaceHighPressureRows
@[expose] public section

/-!
# The new finite warning price

The leading term charges the full marginal reads, not the thinned reads.
Only the quadratic remainder is priced through Jensen, so there is no
requirement that the removed marks have finite inverse moment.
-/
noncomputable section
namespace Response.SATSign.Tagged
open MeasureTheory Finset
open Response.SAT
open Response.ER (UnitInterval Law)
open Response.SATModel.Field

theorem variance (B : Law) :
    (1-lawMoment B 1)^2 ≤ ∫ s, (1-s.val)^2 ∂B.toMeasure := by
  let t := 1-lawMoment B 1
  have he : (∫ s, (1-s.val) ∂B.toMeasure) = t := by
    rw [integral_sub (integrable_const _) (compact_int (by fun_prop)),integral_const,
      probReal_univ,one_smul]
    simp only [t,lawMoment,pow_one]
  have hi : Integrable (fun x : UnitInterval => (1-x.val)^2) B.toMeasure :=
    compact_int (by fun_prop)
  have hh : Integrable (fun x : UnitInterval => 1-x.val) B.toMeasure :=
    compact_int (by fun_prop)
  have h : 0 ≤ ∫ s, (1-s.val)^2-2*t*(1-s.val)+t^2 ∂B.toMeasure :=
    integral_nonneg fun s => by simp only [Pi.zero_apply]; linarith only [sq_nonneg (1-s.val-t)]
  have hh₁ : Integrable (fun s : UnitInterval => (1-s.val)^2-2*t*(1-s.val)) B.toMeasure :=
    hi.sub (hh.const_mul (2*t))
  rw [integral_add hh₁ (integrable_const _),
    integral_sub hi (hh.const_mul _),integral_const_mul,integral_const,probReal_univ,one_smul,he] at h
  change t^2 ≤ _
  linarith only [h]

theorem leading (Γ : ChannelLaw) {d : ℝ} {P : Law} (hd : d ∈ Rates) (hd' : 0 ≤ d)
    (hP : P ∈ Response.SATModel.Field.Box) (j : ℕ)
    (hCal : Calibrated (armPrior d P) (armPair d Γ))
    (hP' : 0 < highWMoment (pushPair avoid_cont Γ Γ) 0)
    (h₂ : 0 < highWMoment (highBlueMark j (pushPair avoid_cont Γ Γ)) 0) :
    let M := pushPair avoid_cont Γ Γ
    let F := highProductPoisson (d*highWMoment M 0) (highTiltScalar M hP')
    let B := highTiltScalar (highBlueMark j M) h₂
    taggedAmount d Γ j ≤ highBlueR d Γ j 0 *
      (normal d M * highBlueResponse (highAverageOpp (armPrior d P)) F B) := by
  let M := pushPair avoid_cont Γ Γ
  let B := highTiltScalar (highBlueMark j M) h₂
  let F := highProductPoisson (d*highWMoment M 0) (highTiltScalar M hP')
  let A := armPrior d P
  have h := highPriorWeightedResponse F B A A (c:=normal d M)
    (by
      intro G hG
      have H := highBlue_weightedRead (pushPair avoid_cont Γ Γ) hd' hP' G hG
      rw [highWeighted_actual_arm] at H
      exact H.symm.trans (highCalibrated_weighted_projection hCal hG)) 25
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (highBlueR_nonneg hd' Γ j 0))
  rw [taggedAmount,mul_sum]
  refine sum_le_sum fun t ht => ?_
  have he := mul_le_mul_of_nonneg_right
    (coeff_le hd hP (t:=t+1) (by omega) (mem_range.mp ht))
    (highBlueR_nonneg hd' Γ j (t+1))
  refine he.trans_eq ?_
  rw [highBlueR_col Γ j (t+1) h₂]
  exact mul_left_comm _ _ _

theorem price (Γ : ChannelLaw) {d : ℝ} {P : Law} (hd : d ∈ Rates) (hd' : 0 ≤ d)
    (hP : P ∈ Response.SATModel.Field.Box) (j : ℕ)
    (hCal : Calibrated (armPrior d P) (armPair d Γ))
    (hP' : 0 < highWMoment (pushPair avoid_cont Γ Γ) 0)
    (h₁ : 0 < highWMoment (highRetainedMark j (pushPair avoid_cont Γ Γ)) 0)
    (h₂ : 0 < highWMoment (highBlueMark j (pushPair avoid_cont Γ Γ)) 0)
    {K : ℝ} (hK : 0 ≤ K)
    (hs : ∀ x y z : UnitInterval, let g := highAverageOpp (armPrior d P)
      g (mult (mult x y) z) - g (mult x y) - (g (mult x z) - g x) ≤ K*(1-z.val)*(1-y.val)) :
    let M := pushPair avoid_cont Γ Γ
    let p := taggedP d M j
    (1-p)*(taggedAmount d Γ j - normal d M*K/2 * highBlueR d Γ j 0 * highBlueR d Γ j 2) ≤
      ∫ u:Input, highBlueResidual j p u * highAverageOpp (armPrior d P) u.1
        ∂(armPair d Γ).toMeasure := by
  let M := pushPair avoid_cont Γ Γ
  let B := highTiltScalar (highBlueMark j M) h₂
  let ρ := d*highWMoment (highBlueMark j M) 0
  let F := highProductPoisson (d*highWMoment M 0) (highTiltScalar M hP')
  let N := highProductPoisson (d*highWMoment (highRetainedMark j M) 0) (highTiltScalar _ h₁)
  let A := armPrior d P
  let g := highAverageOpp A
  let c := normal d M
  have hc : 0 ≤ c := (normal_pos _ _).le
  have hρ : 0 ≤ ρ := mul_nonneg hd' h₂.le
  have hFG : F=pushScalar mult_cont N (highProductPoisson ρ B) :=
    highBlue_poisson_split j M hd' hP' h₁ h₂
  have hG := price_omitted (avg_cont A) (highAverageOpp_bdd A) hs N B hρ
  dsimp only at hG
  rw [← hFG] at hG
  have hL := leading Γ hd hd' hP j hCal hP' h₂
  dsimp only at hL
  rw [highBlueR_zero] at hL
  change taggedAmount d Γ j ≤ ρ*(c*highBlueResponse g F B) at hL
  have hV := mul_le_mul_of_nonneg_left (variance B) (mul_nonneg (mul_nonneg hc hK) (sq_nonneg ρ))
  have hQ : taggedAmount d Γ j - c*K/2 * highBlueR d Γ j 0 * highBlueR d Γ j 2 ≤
      c*((∫ x, g x ∂F.toMeasure)-(∫ x, g x ∂N.toMeasure)) := by
    rw [highBlueR_col Γ j 2 h₂,highBlueR_zero]
    change taggedAmount d Γ j - c*K/2 * ρ * (ρ*(∫ s,(1-s.val)^2 ∂B.toMeasure)) ≤ _
    change ρ*highBlueResponse g F B-ρ^2*(K*(1-lawMoment B 1)^2)/2 ≤
      (∫ x, g x ∂F.toMeasure)-(∫ x, g x ∂N.toMeasure) at hG
    linarith only [hL,hV,mul_le_mul_of_nonneg_left hG hc]
  have hR := tag_residual hd' j (pushPair avoid_cont Γ Γ) hP' h₁ (avg_cont A) (highAverageOpp_antitone A)
  dsimp only at hR
  rw [highWeighted_actual_arm,mul_assoc] at hR
  exact (mul_le_mul_of_nonneg_left hQ (sub_nonneg.mpr (tag_le d M j))).trans hR

#print axioms price
end Response.SATSign.Tagged

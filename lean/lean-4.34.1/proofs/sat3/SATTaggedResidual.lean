module

public import SATTaggedUses
public import Response.SATSign.FaceHighActualPrice
@[expose] public section

/-! Cost of the tagged residual, with the real warning probability p,
rather than the former lower approximation by a common hit. -/
noncomputable section
namespace Response.SATSign.Tagged
open MeasureTheory Set
open Response.SAT
open Response.ER (UnitInterval Law)

def normal (d : ℝ) (P : ChannelLaw) : ℝ := Real.exp (d*(highWMoment P 0-1))
def taggedP (d : ℝ) (P : ChannelLaw) (j : ℕ) : ℝ :=
  1-(∫ x, left j x.2 ∂(highWeightedPoisson d P).toMeasure)/normal d P

theorem normal_pos (d : ℝ) (P : ChannelLaw) : 0 < normal d P := Real.exp_pos _

theorem tag_eq (d : ℝ) (P : ChannelLaw) (j : ℕ) :
    (∫ x, left j x.2 ∂(highWeightedPoisson d P).toMeasure) =
      (1-taggedP d P j) * normal d P := by
  rw [taggedP,sub_sub_cancel,div_mul_cancel₀ _ (normal_pos d P).ne']

theorem tag_mass {d : ℝ} (hd : 0 ≤ d) (P : ChannelLaw) (j : ℕ) :
    (∫ x, x.2.val*(1-x.2.val)^j ∂(highWeightedPoisson d P).toMeasure) =
      taggedP d P j * normal d P := by
  let U := (highWeightedPoisson d P).toMeasure
  have h : (∫ x, x.2.val ∂U) = normal d P := by
    simpa only [U,normal,highWMoment,pow_zero,mul_one] using highWeighted_poissonMoment hd P 0
  have ht := tag_eq d P j
  have he : (∫ x, left j x.2 ∂U) =
      (∫ x, x.2.val ∂U) - ∫ x, x.2.val*(1-x.2.val)^j ∂U := by
    rw [← integral_sub (compact_int (by fun_prop)) (compact_int (by fun_prop))]
    apply integral_congr_ae
    filter_upwards [] with x
    unfold left
    ring
  rw [h,ht] at he
  change (∫ x, x.2.val*(1-x.2.val)^j ∂U) = _
  linarith only [he]

theorem tag_le (d : ℝ) (P : ChannelLaw) (j : ℕ) : taggedP d P j ≤ 1 := by
  unfold taggedP
  refine sub_le_self _ (div_nonneg (integral_nonneg ?_) (normal_pos _ _).le)
  intro x
  exact mul_nonneg x.2.property.1 (sub_nonneg.2
    (pow_le_one₀ (sub_nonneg.2 x.2.property.2) (sub_le_self _ x.2.property.1)))

theorem tag_residual {d : ℝ} (hd : 0 ≤ d) (j : ℕ) (P : ChannelLaw)
    (hP : 0 < highWMoment P 0)
    (h₁ : 0 < highWMoment (highRetainedMark j P) 0)
    {g : UnitInterval → ℝ} (hg : Continuous g) (hdec : Antitone g) :
    let F := highProductPoisson (d*highWMoment P 0) (highTiltScalar P hP)
    let N := highProductPoisson (d*highWMoment (highRetainedMark j P) 0) (highTiltScalar _ h₁)
    (1-taggedP d P j) * normal d P * ((∫ x, g x ∂F.toMeasure)-(∫ x, g x ∂N.toMeasure)) ≤
      ∫ x, highBlueResidual j (taggedP d P j) x * g x.1 ∂(highWeightedPoisson d P).toMeasure := by
  let p := taggedP d P j
  let U := (highWeightedPoisson d P).toMeasure
  have h := left_comparison j P h₁ hd hg hdec
  rw [tag_eq] at h
  have he : (∫ x, highBlueResidual j p x * g x.1 ∂U) =
      (1-p)*(∫ x, x.2.val*g x.1 ∂U) - ∫ x, paint (left j) g x ∂U := by
    rw [← integral_const_mul,← integral_sub (compact_int (by fun_prop))
      (compact_int (paint_cont (f:=left j) (by unfold left; fun_prop) hg))]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [paint,left,highBlueResidual]
    ring
  unfold U p at he
  rw [highBlue_weightedRead P hd hP g hg.measurable] at he
  dsimp only
  rw [he]
  unfold normal at h ⊢
  linarith only [h]

#print axioms tag_residual
end Response.SATSign.Tagged

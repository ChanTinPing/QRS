module

public import BookJointSurvivalSharedCutNumerics
public import BookPrivateCavityThinWheelInstantiation
@[expose] public section

/-! Literal accepted-index alignment. The special wheel instantiation
uses a different target mass; it is not substituted for the lower
integer cut. A strictly deeper generic wheel guard can instead be
restricted to the common index. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.BookSingleSurvival.IntegerCut
open Filter
open scoped Topology

theorem lowerCommonM₀_matches_completeMass (n : ℕ) :
    lowerCommonM₀ n = completeMass (n:ℝ) := by
  unfold lowerCommonM₀ completeMass
  rw [Nat.cast_choose_two]

theorem lowerCommonD_matches_wheelDensity (n : ℕ) :
    lowerCommonD n = wheelCutDensity n (completeMass (n:ℝ)) (lowerCommonSteps n) := by
  rw [← lowerCommonM₀_matches_completeMass]
  rfl

theorem shared_integer_cut_before_deeper_wheel :
    ∀ᶠ n : ℕ in atTop, lowerCommonSteps n ≤ thinAcceptedSteps (sharedCutEta/2) (n:ℝ) := by
  have hη : 0 < sharedCutEta/2 := by norm_num [sharedCutEta]
  have hs := ((tendsto_rpow_atTop hη).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)).eventually_ge_atTop (2:ℝ)
  filter_upwards [hs,eventually_ge_atTop (2:ℕ)] with n hh hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  change (2:ℝ) ≤ (n:ℝ)^(sharedCutEta/2) at hh
  have hM : (n:ℝ)^2/4 ≤ completeMass (n:ℝ) := by
    unfold completeMass
    nlinarith only [mul_nonneg (show (0:ℝ) ≤ n by linarith) (show 0 ≤ (n:ℝ)-2 by linarith)]
  have hP : thinTargetMass (sharedCutEta/2) (n:ℝ) ≤
      completeMass (n:ℝ)*polynomialTarget sharedCutEta n := by
    have hq := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hn₀.le (3/2+sharedCutEta/2))
    rw [← Real.rpow_add hn₀,show sharedCutEta/2+(3/2+sharedCutEta/2)=3/2+sharedCutEta by ring] at hq
    have hw := mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hn₀.le (sharedCutEta-1/2))
    rw [div_mul_eq_mul_div,←Real.rpow_two,←Real.rpow_add hn₀,
      show (2:ℝ)+(sharedCutEta-1/2)=3/2+sharedCutEta by ring] at hw
    unfold thinTargetMass polynomialTarget
    linarith only [hq,hw]
  unfold lowerCommonSteps JSP960.BookSingleSurvival.IntegerCut.actualCut
  unfold chosenCut thinAcceptedSteps
  apply Nat.floor_mono
  change lowerCommonM₀ n*(1-polynomialTarget sharedCutEta n)/3 ≤ _
  rw [lowerCommonM₀_matches_completeMass]
  linarith only [hP]

end JSP960.BookJointSurvival.Timeline


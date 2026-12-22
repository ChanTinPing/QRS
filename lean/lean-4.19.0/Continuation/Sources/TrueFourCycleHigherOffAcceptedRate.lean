module

public import TrueFourCycleHigherOffSameMOneSided
public import TrueFourCycleHigherOffFixedCellAverage
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open Filter Finset
open scoped BigOperators Topology Classical
noncomputable section

def prefixHigherOffNumerator (n : ℕ) (g : Graph) : ℝ :=
  cycleFold (nativeRimHigherOff (n:=n) (physicalCompleteOffers n) g (nativePrefixMeanDensity n g))

theorem weighted_tail_guarded_absolute {H : Type*} (D : OutcomeLaw H)
    (good : H→Bool) (A : H→Prop) (f : H→ℝ) (t : ℝ) (ht : 0<t)
    (hTest : ∀ w∈D.outcomes,good w=true → A w → t≤|f w|) :
    prob D (fun w=>decide (A w)) ≤ prob D (fun w=> !good w) +
      mean D (fun w=>if good w then |f w| else 0)/t := by
  unfold prob mean
  rw [Finset.sum_div,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w hw
  rw [mul_div_assoc,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (D.weight_nonneg w hw)
  by_cases hg : good w=true
  · by_cases hwA : A w
    · have hF : 1≤|f w|/t := (le_div_iff₀ ht).mpr (by simpa using hTest w hw hg hwA)
      simpa [hg,hwA,bit] using hF
    · simp [hg,hwA,bit,div_nonneg (abs_nonneg _) ht.le]
  · have hh : good w=false := Bool.eq_false_iff.mpr hg
    cases h : decide (A w) <;> simp [hh,h,bit]

theorem higher_off_accepted_prefix_rate_from_cells
    (good : ∀ n,PrefixTrace (lowerCommonSteps n)→Bool) {c K : ℝ}
    (hc : 0<c) (_hK : 0≤K)
    (hGood : Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=> !good n w)) atTop (𝓝 0))
    (hPaid : ∀ᶠ n : ℕ in atTop,
      mean (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
        (fun w=>if good n w then
          |prefixHigherOffNumerator n (host (physicalCompleteGraph n) w)| else 0) ≤
        K*(n:ℝ)^(121/100:ℝ))
    (hCap : ∀ᶠ n : ℕ in atTop,∀ w,good n w=true →
      c*(n:ℝ)^(3/2:ℝ) ≤ 8*nativeC4DensityCapacity n
        (nativePrefixMeanDensity n (host (physicalCompleteGraph n) w)))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (prefixHigherOffNormalized n (host (physicalCompleteGraph n) w)< -ε)))
      atTop (𝓝 0) := by
  have hTail : Tendsto (fun n : ℕ=>
      (K/(ε*c))*(n:ℝ)^(-(29/100):ℝ)) atTop (𝓝 0) := by
    have h0 := ((tendsto_rpow_neg_atTop (show 0<(29/100:ℝ) by norm_num)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)).const_mul (K/(ε*c))
    simpa using h0
  have hUpper := hGood.add hTail
  rw [add_zero] at hUpper
  apply squeeze_zero' (Eventually.of_forall (fun n=>by
    apply sum_nonneg; intro w hw
    exact mul_nonneg ((prefixLaw _ _ _).weight_nonneg w hw) (by unfold bit; split <;> norm_num))) _ hUpper
  filter_upwards [hPaid,hCap,eventually_ge_atTop (1:ℕ)] with n hPaid hCap hn
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  let D := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
  let F := fun (w : PrefixTrace (lowerCommonSteps n))=>prefixHigherOffNumerator n (host (physicalCompleteGraph n) w)
  let cap := fun (w : PrefixTrace (lowerCommonSteps n))=>8*nativeC4DensityCapacity n (nativePrefixMeanDensity n (host (physicalCompleteGraph n) w))
  let t := ε*c*(n:ℝ)^(3/2:ℝ)
  have ht : 0<t := by dsimp [t]; positivity
  have hMark := weighted_tail_guarded_absolute D (good n)
    (fun w=>prefixHigherOffNormalized n (host (physicalCompleteGraph n) w)< -ε) F t ht
    (by
      intro w _ hgw hw
      have hCp : 0<cap w := lt_of_lt_of_le (by positivity : 0<c*(n:ℝ)^(3/2:ℝ)) (hCap w hgw)
      change F w / cap w < -ε at hw
      have hL := (div_lt_iff₀ hCp).mp hw
      have hh : ε * (c * (n : ℝ) ^ (3/2 : ℝ)) ≤ ε * cap w :=
        mul_le_mul_of_nonneg_left (hCap w hgw) hε.le
      have hAbs := neg_le_abs (F w)
      change ε*c*(n:ℝ)^(3/2:ℝ)≤|F w|
      nlinarith only [hL,hh,hAbs])
  apply hMark.trans
  apply add_le_add_right
  calc
    _ ≤ (K*(n:ℝ)^(121/100:ℝ))/t := div_le_div_of_nonneg_right hPaid ht.le
    _ = _ := by
      dsimp [t]
      rw [show (- (29/100):ℝ)=121/100-3/2 by norm_num, Real.rpow_sub hn']
      ring

#print axioms higher_off_accepted_prefix_rate_from_cells
end
end JSP960.TrueFourCycle

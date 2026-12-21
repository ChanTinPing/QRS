module

public import TrueFourCycleHigherOffNativeBinRosterIdentity
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival
open MeasureTheory Set Finset Filter
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.IntegerCut
open scoped Classical Topology
noncomputable section

/-- The raw failure is never conditioned on its cell. It is set to empty on
prefixes outside the fixed bin and charged under the original prefix law. -/
theorem higher_off_restricted_raw_fee {H : Type*} (D : OutcomeLaw H)
    {X : H→Type*} [∀ h,MeasurableSpace (X h)]
    (μ : ∀ h,Measure (X h)) (good : H→Prop) (bad : ∀ h,Set (X h))
    (b : ℝ) (hb : 0≤b)
    (hPoint : ∀ h∈D.outcomes,good h→(μ h (bad h)).toReal≤b) :
    mixedClockMass D μ (fun h=>{x | good h ∧ x∈bad h})≤b := by
  unfold mixedClockMass
  calc
    _ ≤ ∑ h∈D.outcomes,D.weight h*b := by
      apply Finset.sum_le_sum
      intro h hh
      apply mul_le_mul_of_nonneg_left _ (D.weight_nonneg h hh)
      by_cases hg : good h
      · simpa [hg] using hPoint h hh hg
      · simp [hg,hb]
    _ = b := by rw [←Finset.sum_mul,D.total,one_mul]

/-- Pass the fixed-bin payments through the exact q_H denominator. This is a
one-sided statement; it requires no concentration at a putative C4 constant. -/
theorem higher_off_actual_normalized_of_paid_numerator
    (good : ∀ n, PrefixTrace
      (lowerCommonSteps n)→Bool)
    (hGood : Filter.Tendsto (fun n=>prob
      (prefixLaw
        (physicalCompleteOffers n)
        (lowerCommonSteps n)
        (physicalCompleteGraph n))
      (fun w=> !good n w)) Filter.atTop (𝓝 0))
    (hPaid : ∀ᶠ n : ℕ in Filter.atTop,
      mean (prefixLaw
        (physicalCompleteOffers n)
        (lowerCommonSteps n)
        (physicalCompleteGraph n))
        (fun w=>if good n w then
          |prefixHigherOffNumerator n (host
            (physicalCompleteGraph n) w)| else 0) ≤
        2048*(n:ℝ)^(121/100:ℝ))
    (hCanon : ∀ᶠ n : ℕ in Filter.atTop,∀ w,good n w=true →
      Canonical (host
        (physicalCompleteGraph n) w))
    (hForecast : ∀ n w,good n w=true →
      higherOffActualForecastGood n (host
        (physicalCompleteGraph n) w)=true)
    (ε : ℝ) (hε : 0<ε) :
    Filter.Tendsto (fun n=>prob
      (prefixLaw
        (physicalCompleteOffers n)
        (lowerCommonSteps n)
        (physicalCompleteGraph n))
      (fun w=>decide (prefixHigherOffNormalized n
        (host
          (physicalCompleteGraph n) w)< -ε))) Filter.atTop (𝓝 0) := by
  apply higher_off_accepted_prefix_rate_from_cells good (c:=(1/256:ℝ)) (K:=2048)
    (by norm_num) (by norm_num) hGood hPaid _ ε hε
  filter_upwards [hCanon,eventually_higher_off_native_density_and_capacity] with n hC hD
  intro w hw
  exact (hD _ (hC w hw) (hForecast n w hw)).2.2

#print axioms higher_off_restricted_raw_fee
#print axioms higher_off_actual_normalized_of_paid_numerator
end
end JSP960.TrueFourCycle

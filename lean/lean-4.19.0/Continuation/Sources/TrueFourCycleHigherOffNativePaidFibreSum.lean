module

public import TrueFourCycleHigherOffActualCellPaid
public import TrueFourCycleHigherOffBinPaymentRate
public import TrueFourCycleHigherOffNativeNumeratorAggregate
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival JSP960.CodegreeMomentAssembly
open Filter Finset MeasureTheory Set
open scoped BigOperators Topology Classical
noncomputable section

/-- The native guarded numerator takes both native clock payments on the same
typed fibre of each fixed bin. Membership is imposed by the bin's keep gate,
not by renormalizing the prefix law. -/
theorem higher_off_native_paid_fibres_to_numerator
    (n : ℕ) (hn : 1≤n)
    (keep : PrefixTrace (lowerCommonSteps n)→Bool)
    (cell : PrefixTrace (lowerCommonSteps n)→HigherOffTuple n→Finset (Fin 6))
    (p : ℝ) (hp : 0≤p ∧ p≤(n:ℝ)^(-49/100:ℝ)) :
    let T := physicalCompleteOffers n
    let g := physicalCompleteGraph n
    let D := prefixLaw T (lowerCommonSteps n) g
    let q := fun w => nativePrefixMeanDensity n (host g w)
    (∀ w∈D.outcomes,keep w=true → 0≤q w ∧ q w≤(n:ℝ)^(-49/100:ℝ)) →
    (∀ v bin,
      (∀ w∈D.outcomes,keep w=true →
        higherOffLiteralBinContribution n (host g w) (cell w) v bin=0) ∨
      ∃ (X : PrefixTrace (lowerCommonSteps n)→Type) (_inst : ∀ w,MeasurableSpace (X w))
        (clock : ∀ w,Measure (X w)) (excess rawBad : ∀ w,Set (X w)) (r ell : ℕ),
        letI := _inst
        4≤r+ell ∧
        (∀ w∈D.outcomes,keep w=true →
          |higherOffLiteralBinContribution n (host g w) (cell w) v bin|≤
            q w^ell*((clock w (excess w)).toReal+(clock w (rawBad w)).toReal)) ∧
        mixedClockMass D clock excess≤(n:ℝ)^(113/100:ℝ)*p^(r+4) ∧
        mixedClockMass D clock rawBad≤(n:ℝ)^(-10:ℝ)) →
    mean D (fun w=>if keep w then |prefixHigherOffNumerator n (host g w)| else 0) ≤
      2048*(n:ℝ)^(121/100:ℝ) := by
  intro T g D q hQ hFibre
  apply higher_off_native_guarded_numerator_of_paid_bins n hn keep cell
  intro v bin
  rcases hFibre v bin with hz|⟨X,inst,clock,excess,rawBad,r,ell,hCount,hPoint,hEx,hRaw⟩
  · have h : mean D (fun w=>if keep w then
        |higherOffLiteralBinContribution n (host g w) (cell w) v bin| else 0)=0 := by
      unfold mean
      apply Finset.sum_eq_zero
      intro w hw
      by_cases hK : keep w=true
      · simp [hK,hz w hw hK]
      · simp [show keep w=false from Bool.eq_false_iff.mpr hK]
    rw [h]
    positivity
  · letI : ∀ w,MeasurableSpace (X w) := inst
    exact higher_off_paid_one_cell_rate D clock excess rawBad keep q
      (fun w=>higherOffLiteralBinContribution n (host g w) (cell w) v bin)
      n p r ell (by exact_mod_cast hn) hp hCount hQ hPoint hEx hRaw

#print axioms higher_off_native_paid_fibres_to_numerator
end
end JSP960.TrueFourCycle

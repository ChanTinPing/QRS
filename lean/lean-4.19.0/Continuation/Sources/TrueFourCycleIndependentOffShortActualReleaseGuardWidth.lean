module

public import TrueFourCycleIndependentOffShortActualReleaseGuard
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset JSP960.TrueFourCycle JSP960.TerminalDegreeAdaptive JSP960.BookPrivateCavity
open JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

private theorem off_short_guarded_restrict_nonnegative (T : Finset Offer)
    (A B : ℕ→Graph→Prop) (f : Graph→ℝ) (hf : ∀ G,0≤f G)
    (hAB : ∀ i G,A i G→B i G) (k i : ℕ) (G : Graph) :
    guardedHostMean T A f k i G≤guardedHostMean T B f k i G := by
  have hPos : ∀ k i G,0≤guardedHostMean T B f k i G := by
    intro k
    induction k with
    | zero => intro i G; unfold guardedHostMean; split; exact hf G; exact le_rfl
    | succ k ih =>
      intro i G
      unfold guardedHostMean
      split
      · apply div_nonneg (Finset.sum_nonneg (fun t _=>ih _ _)) (Nat.cast_nonneg _)
      · exact le_rfl
  induction k generalizing i G with
  | zero =>
    by_cases h : A i G
    · simp [guardedHostMean,h,hAB _ _ h]
    · simpa only [guardedHostMean,ite_eq_right h] using hPos 0 i G
  | succ k ih =>
    by_cases h : A i G
    · simp only [guardedHostMean,ite_eq_left h,ite_eq_left (hAB _ _ h)]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun t _=>ih _ _)) (Nat.cast_nonneg _)
    · simpa only [guardedHostMean,ite_eq_right h] using hPos (k+1) i G

/-- Simultaneous true marked widths at all physical arm splits, on
the exact intersection guard used for the original one-sided tail. -/
theorem off_short_release_actual_all_stopped_local_width (L : ℕ) (base : Offer) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∀ d : ℕ,∀ a≤L,∀ b≤L,
      let h := wheelCutDensity N (lowerCommonM₀ N) i
      guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
        (fun G=>h⁻¹^(a+1+b)*((degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).card:ℝ))
        i 0 (physicalCompleteGraph N)≤offShortReleaseLocalWidth a b*((N:ℝ)*h) := by
  let a := offShortReleaseCutA
  let c := a/12
  have hc : 0<c := by norm_num [c,a,offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM]
  have hca : 6*c≤a := by
    dsimp only [c] at hc ⊢
    linarith only [hc]
  have ha : a≤2*sharedCutEta := by norm_num [a,offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have hcm : 6*c≤1/2 := by norm_num [c,a,offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM]
  have hAll : ∀ᶠ N : ℕ in atTop,∀ p : Fin (L+1)×Fin (L+1),
      ∀ i≤lowerCommonSteps N,∀ d : ℕ,
      let h := wheelCutDensity N (lowerCommonM₀ N) i
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (fun G=>h⁻¹^(p.1.val+1+p.2.val)*((degreeGateNativeMarkedSector N d
          (p.1.val+1) (p.2.val+1) 1 G).card:ℝ)) i 0 (physicalCompleteGraph N)≤
        offShortReleaseLocalWidth p.1.val p.2.val*((N:ℝ)*h) := by
    filter_upwards [Filter.eventually_all.mpr (fun p : Fin (L+1)×Fin (L+1)=>
      off_short_release_actual_normalized_local_width hc hca ha hcm p.1.val p.2.val base)] with n hn
    exact hn
  filter_upwards [hAll] with N hN
  intro i hi d l hl r hr h
  have hPos : 0≤h := by unfold h wheelCutDensity; positivity
  have h := hN (⟨l,by omega⟩,⟨r,by omega⟩) i hi d
  refine le_trans (off_short_guarded_restrict_nonnegative (physicalCompleteOffers N)
    (offShortReleaseGood N) (t4ActualGood N a) _ (fun G=>by positivity)
    (fun _ _ h=>h.2.1) i 0 (physicalCompleteGraph N)) h

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

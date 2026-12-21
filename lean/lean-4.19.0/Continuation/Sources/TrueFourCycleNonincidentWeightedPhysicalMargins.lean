module

public import TrueFourCycleNonincidentSubrosterProjection
public import TrueFourCycleNonincidentClipDifference
public import TrueFourCycleNonincidentActualMarkov
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.CodegreeMomentAssembly
open JSP960.BookJointSurvival MeasureTheory Set
open JSP960.BookSingleSurvival.Catalog
open scoped BigOperators Classical
open JSP960.BookPrivateCavity JSP960.RemovalTerminalLaw FirstRead
noncomputable section

/-- Combine physical section bounds across accepted prefixes, with no
probabilistic independence between the two available mask changes. -/
theorem nonincident_annealed_two_prices {H X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (Q : OutcomeLaw H) (good : H→Prop) (ν : Measure X) (ρ : Measure Y)
    (d : H→ℝ) (U : H→Set X) (V : H→Set Y)
    (h : ∀ w∈Q.outcomes,good w→d w≤(ν (U w)).toReal+(ρ (V w)).toReal) :
    (∑ w∈Q.outcomes,Q.weight w*(if good w then d w else 0))≤
      mixedClockMass Q (fun _=>ν) U+mixedClockMass Q (fun _=>ρ) V := by
  classical
  unfold mixedClockMass
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w hw
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (Q.weight_nonneg w hw)
  by_cases hg : good w
  · simpa [hg] using h w hw hg
  · simpa [hg] using add_nonneg (ENNReal.toReal_nonneg (a:=ν (U w)))
      (ENNReal.toReal_nonneg (a:=ρ (V w)))

set_option maxHeartbeats 1200000 in
/-- Apply the foregoing to a same-roster double masked survival change.
The fixed numeric masks/root are chosen before observing the prefix;
eligible suffix catalogues are allowed to be genuinely random. -/
theorem nonincident_actual_two_prices_against_prefix
    {H I : Type*} [Fintype I] (Q : OutcomeLaw H) (good : H→Prop)
    (off₁ off₂ : I) (z₁ z₂ : Offer) (e opp : Edge) (seed₁ seed₂ : Finset Edge) (y₁ y₂ n : ℕ)
    (host : H→Graph) (roster : H→List Offer) (s : ℝ) (hs : s≤1)
    (cfg₁ : ∀ w,Option (NativeNonincidentCase I off₁ z₁ (host w) seed₁ y₁ n))
    (cfg₂ : ∀ w,Option (NativeNonincidentCase I off₂ z₂ (host w) seed₂ y₂ n))
    (d : H→ℝ)
    (hZ : z₁≠z₂) (hOpp₁ : opp∈z₁.edges) (hOpp₂ : opp∈z₂.edges)
    (hD : ∀ w∈Q.outcomes,good w→
      let μ : Measure (OfferType (roster w)→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
      let R := (roster w).filter fun U=>decide (U≠z₁ ∧ U≠z₂)
      let A : Set (OfferType (roster w)→ℝ) := {x | e∈
        (scan (host w) (openedOrder (roster w) (forwardNamedPrio x) s)).1}
      let B : Set (OfferType (roster w)→ℝ) := {x | e∈
        (scan (host w) (openedOrder R (forwardNamedPrio x) s)).1}
      d w≤|(μ A).toReal-(μ B).toReal|)
    (hFaces : ∀ w∈Q.outcomes,good w→0<d w→
      (∃ K₁ K₂,cfg₁ w=some K₁ ∧ cfg₂ w=some K₂ ∧
        K₁.os=(roster w).filter (fun T=>decide (T≠z₂)) ∧
        K₂.os=(roster w).filter (fun T=>decide (T≠z₁)) ∧
        (roster w).Nodup ∧ (host w).Nodup ∧ K₁.e.val=e ∧ K₂.e.val=e) ∨
      (∃ K₁,cfg₁ w=some K₁ ∧ roster w=K₁.os ∧ K₁.e.val=e ∧
        ((roster w).filter fun T=>decide (T≠z₁ ∧ T≠z₂)) =
          K₁.os.filter (fun T=>decide (T≠z₁))) ∨
      (∃ K₂,cfg₂ w=some K₂ ∧ roster w=K₂.os ∧ K₂.e.val=e ∧
        ((roster w).filter fun T=>decide (T≠z₁ ∧ T≠z₂)) =
          K₂.os.filter (fun T=>decide (T≠z₂)))) :
    let E₁ (w : H) : Set (ClockWithout off₁→ℝ) := {x | good w ∧ ∃ K,cfg₁ w=some K ∧
      nativeCutoffDiscrepant K.label K.pivot (K.localTape x) s K.e}
    let E₂ (w : H) : Set (ClockWithout off₂→ℝ) := {x | good w ∧ ∃ K,cfg₂ w=some K ∧
      nativeCutoffDiscrepant K.label K.pivot (K.localTape x) s K.e}
    (∑ w∈Q.outcomes,Q.weight w*(if good w then d w else 0))≤
      mixedClockMass Q (fun _=>PriorityClockLaw.clockMeasure clockMeasure) E₁+
      mixedClockMass Q (fun _=>PriorityClockLaw.clockMeasure clockMeasure) E₂ := by
  classical
  intro E₁ E₂
  apply nonincident_annealed_two_prices
  intro w hw hg
  by_cases hd : 0<d w
  · rcases hFaces w hw hg hd with hBoth|hOnly₁|hOnly₂
    · obtain ⟨K₁,K₂,hK₁,hK₂,hR₁,hR₂,hN,hG,he₁,he₂⟩ := hBoth
      have hPrice := two_physical_nonincident_canonical_prices K₁ K₂ (roster w)
        hN hR₁ hR₂ hG hZ e opp he₁ he₂ hOpp₁ hOpp₂ s hs
      refine (hD w hw hg).trans (hPrice.trans ?_)
      apply add_le_add
      · apply ENNReal.toReal_mono (by unfold PriorityClockLaw.clockMeasure; exact measure_ne_top _ _)
        exact measure_mono fun x hx=>⟨hg,K₁,hK₁,hx⟩
      · apply ENNReal.toReal_mono (by unfold PriorityClockLaw.clockMeasure; exact measure_ne_top _ _)
        exact measure_mono fun x hx=>⟨hg,K₂,hK₂,hx⟩
    · obtain ⟨K,hK,hRo,he,hOff⟩ := hOnly₁
      have hh := hD w hw hg
      dsimp only at hh
      rw [hOff,hRo,←he,abs_sub_comm] at hh
      refine hh.trans ((actual_nonincident_survival_marginals_paid K s hs).trans ?_)
      apply le_add_of_le_of_nonneg _ ENNReal.toReal_nonneg
      apply ENNReal.toReal_mono (by unfold PriorityClockLaw.clockMeasure; exact measure_ne_top _ _)
      exact measure_mono fun x hx=>⟨hg,K,hK,hx⟩
    · obtain ⟨K,hK,hRo,he,hOff⟩ := hOnly₂
      have hh := hD w hw hg
      dsimp only at hh
      rw [hOff,hRo,←he,abs_sub_comm] at hh
      refine hh.trans ((actual_nonincident_survival_marginals_paid K s hs).trans ?_)
      apply le_add_of_nonneg_of_le ENNReal.toReal_nonneg
      apply ENNReal.toReal_mono (by unfold PriorityClockLaw.clockMeasure; exact measure_ne_top _ _)
      exact measure_mono fun x hx=>⟨hg,K,hK,hx⟩
  · exact (le_of_not_gt hd).trans (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

end
end JSP960.TrueFourCycle

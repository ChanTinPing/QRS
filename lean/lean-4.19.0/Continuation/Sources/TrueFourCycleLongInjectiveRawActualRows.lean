module

public import TrueFourCycleLongInjectiveRawPairCount
public import TrueFourCycleLongInjectiveSharpStripe
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival.Timeline
open scoped Classical BigOperators
noncomputable section

/-- Genuine actual cover rows paid at the sharper same-cut state. An
edge outside the physical graph has no eligible incident offer. -/
theorem longInjective_actual_raw_row_cap (n : ℕ) (hn : 12≤n) (z : TrackingState)
    (hi : z.index≤sharedBFLH n) (hg : physicalCompleteStateOK n z)
    (hStrip : longInjectiveStripe n z) (hδ : longInjectiveDelta n z.index≤1)
    (hh : 1≤sharedBFLD n z.index) :
    let T := liveProposals (physicalCompleteOffers n) z.graph
    let h := sharedBFLD n z.index
    let D := ⌈2*h⌉₊
    (D:ℝ)≤3*h ∧ ∀ e p,(degreeGateFirstOffers T e p).card≤D := by
  intro T h D
  have hh₀ : 0≤h := zero_le_one.trans hh
  have hD₀ := Nat.le_ceil (2*h)
  have hD₁ := Nat.ceil_lt_add_one (show 0≤2*h by positivity)
  refine ⟨by linarith only [hh,hD₁],fun e p => ?_⟩
  have hs : degreeGateFirstOffers T e p⊆edgeHitChoices T e := by
    intro t ht
    obtain ⟨ht,_,he⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨ht,he⟩
  refine (Finset.card_le_card hs).trans ?_
  by_cases he : e∈z.graph
  · have H := (longInjective_actual_live_row hn z hi hg hStrip).2.2.2.2 e he
    rw [←incidence_live_eq_tracking,incidence_eq_edgeHitChoices] at H
    have H' := (abs_le.mp H).2
    have hMul := mul_le_mul_of_nonneg_right hδ hh₀
    have hRow : ((edgeHitChoices T e).card:ℝ)≤2*h := by linarith only [H',hMul]
    exact_mod_cast hRow.trans hD₀
  · have hE : edgeHitChoices T e=∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro τ hτ
      obtain ⟨ht,he'⟩ := Finset.mem_filter.mp hτ
      obtain ⟨h₁,h₂,h₃⟩ := (Finset.mem_filter.mp ht).2
      simp only [Offer.edges,List.mem_cons,List.not_mem_nil,or_false] at he'
      rcases he' with rfl|rfl|rfl
      · exact he h₁
      · exact he h₂
      · exact he h₃
    simp [hE]

#print axioms longInjective_actual_raw_row_cap
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

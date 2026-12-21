module

public import TrueFourCycleIndependentOffFreshActualConePayment
public import TrueFourCycleIndependentOffFreshActualTrunkBuild
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical ENNReal BigOperators
noncomputable section

theorem off_fresh_literal_mark_antichain (V W : DegreeGateWord) (τ : Offer)
    (hDiff : (V,τ)≠(W,τ)) (hFresh : ∀ z∈V++W,z.1≠τ) :
    ¬DegreeGateClockCone (V,τ) (W,τ) ∧ ¬DegreeGateClockCone (W,τ) (V,τ) := by
  constructor
  · rintro (hEq|⟨c,R,hR⟩)
    · exact hDiff hEq
    · have hZ : (τ,c)∈W := by dsimp only at hR; rw [←hR]; simp
      exact hFresh (τ,c) (List.mem_append.mpr (Or.inr hZ)) rfl
  · rintro (hEq|⟨c,R,hR⟩)
    · exact hDiff hEq.symm
    · have hZ : (τ,c)∈V := by dsimp only at hR; rw [←hR]; simp
      exact hFresh (τ,c) (List.mem_append.mpr (Or.inl hZ)) rfl

theorem off_fresh_literal_mark_not_parent (V : DegreeGateWord) (τ : Offer)
    (hFresh : ∀ z∈V,z.1≠τ) :
    some τ≠degreeGateWordLast none V := by
  unfold degreeGateWordLast
  cases hLast : V.getLast? with
  | none => simp
  | some z =>
    have hz : z∈V := by
      obtain ⟨W,hW⟩ := List.getLast?_eq_some_iff.mp hLast
      rw [hW]
      simp
    intro H
    exact hFresh z hz (Option.some.inj H).symm

/-- Typed fresh marks recovered from the original marked cover, not
chosen anew on the painted physical graph. Roster membership uses the
true incidence and depth; fresh-type exclusion removes the parent
and proves the formal cones are incomparable. -/
theorem off_fresh_actual_chart_mark_roster
    (T : Finset Offer) (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (hT : degreeGateTyped C T) (d : ℕ)
    (m n : Offer) (hm : m∈C.roster) (hn : n∈C.roster)
    (hDiff : m≠n) (hType : C.physical m=C.physical n) :
    let e := degreeGatePaintEdge C.φ (0,1)
    let V := (degreeGateOfferAddress C hs m hm).1
    let W := (degreeGateOfferAddress C hs n hn).1
    let τ := C.physical m
    V.length<d → W.length<d →
    (∀ z∈V++W,z.1≠τ) →
    (V,τ)∈degreeGateDirectRoster T d e none ∧
      (W,τ)∈degreeGateDirectRoster T d e none ∧
      ¬DegreeGateClockCone (V,τ) (W,τ) ∧ ¬DegreeGateClockCone (W,τ) (V,τ) := by
  intro e V W τ hVd hWd hFresh
  have hV := degree_gate_address_allowed C hs T hT (degreeGateBirthParent m) (C.live m hm).1
  have hW := degree_gate_address_allowed C hs T hT (degreeGateBirthParent n) (C.live n hn).1
  have hEndV := degree_gate_address_current C hs (degreeGateBirthParent m) (C.live m hm).1
  have hEndW := degree_gate_address_current C hs (degreeGateBirthParent n) (C.live n hn).1
  change degreeGateWordEnd e V=degreeGatePaintEdge C.φ (degreeGateBirthParent m) at hEndV
  change degreeGateWordEnd e W=degreeGatePaintEdge C.φ (degreeGateBirthParent n) at hEndW
  have hMV : degreeGateWordEnd e V∈τ.edges := by
    rw [hEndV,←List.mem_toFinset,←C.label m hm]
    exact mem_image_of_mem _ (List.mem_toFinset.mpr (by simp [degreeGateBirthParent,Offer.edges]))
  have hNW : degreeGateWordEnd e W∈τ.edges := by
    change degreeGateWordEnd e W∈(C.physical m).edges
    rw [hType,hEndW,←List.mem_toFinset,←C.label n hn]
    exact mem_image_of_mem _ (List.mem_toFinset.mpr (by simp [degreeGateBirthParent,Offer.edges]))
  have hNe : (V,τ)≠(W,τ) := by
    intro he
    apply hDiff
    apply degree_gate_offer_address_injective C hs m n hm hn
    change (V,C.physical m)=(W,C.physical n)
    rw [←hType]
    exact he
  obtain ⟨hNoL,hNoR⟩ := off_fresh_literal_mark_antichain V W τ hNe hFresh
  apply And.intro _ (And.intro _ ⟨hNoL,hNoR⟩)
  · exact (degree_gate_direct_roster_spec T d e none V τ).mpr
      ⟨hV,hVd,hT m hm,
        off_fresh_literal_mark_not_parent V τ (fun z hz=>hFresh z (List.mem_append.mpr (Or.inl hz))),hMV⟩
  · exact (degree_gate_direct_roster_spec T d e none W τ).mpr
      ⟨hW,hWd,hT m hm,
        off_fresh_literal_mark_not_parent W τ (fun z hz=>hFresh z (List.mem_append.mpr (Or.inr hz))),hNW⟩

#print axioms off_fresh_actual_chart_mark_roster
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

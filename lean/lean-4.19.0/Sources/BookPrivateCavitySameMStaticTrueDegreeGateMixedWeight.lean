module

public import BookPrivateCavitySameMStaticTrueDegreeGateVisitFibre
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess MeasureTheory
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_mixed_off_weight_fibres {R : Type*} [CommMonoid R]
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (m n : DegreeGateWordOffer) (hm : m∈degreeGateDirectRoster T d e p)
    (hn : n∈degreeGateDirectRoster T d e p) (F : DegreeGateWord→Offer→R) :
    let U := degreeGateDirectRoster T d e p
    let O := degreeGateMixedOff U e m n
    let V := degreeGateVisitWords U e m n
    (∏ a∈O,F a.1 a.2) =
      ∏ W∈V, ∏ t∈degreeGateFirstOffers T (degreeGateWordEnd e W) (degreeGateWordLast p W)\
        degreeGateVisitSelected T e p m n W,F W t := by
  intro U O V
  have hMaps : ∀ a∈O,a.1∈V := by
    intro a ha
    exact (degree_gate_visit_words_exact T d e p m n hm hn a.1).mpr (mem_filter.mp ha).2.1
  rw [←Finset.prod_fiberwise_of_maps_to hMaps]
  apply Finset.prod_congr rfl
  intro W hW
  have hV := (degree_gate_visit_words_exact T d e p m n hm hn W).mp hW
  have hM := (degree_gate_direct_roster_spec T d e p m.1 m.2).mp hm
  have hN := (degree_gate_direct_roster_spec T d e p n.1 n.2).mp hn
  have hWL : degreeGateAllowedWord T e p W ∧ W.length<d := by
    rcases hV with h|h
    · obtain ⟨ha,hl⟩ := degree_gate_visits_legal T e p m.1 W hM.1 h
      exact ⟨ha,hl.trans_lt hM.2.1⟩
    · obtain ⟨ha,hl⟩ := degree_gate_visits_legal T e p n.1 W hN.1 h
      exact ⟨ha,hl.trans_lt hN.2.1⟩
  let I := degreeGateFirstOffers T (degreeGateWordEnd e W) (degreeGateWordLast p W)\
    degreeGateVisitSelected T e p m n W
  have hI : O.filter (fun a=>a.1=W)=I.image (fun t=>(W,t)) := by
    ext a
    obtain ⟨Z,t⟩ := a
    constructor
    · intro h
      have he := (mem_filter.mp h).2
      change Z=W at he
      subst Z
      refine mem_image.mpr ⟨t,?_ ,rfl⟩
      obtain ⟨ht,hm,hn⟩ := (degree_gate_visit_law_fibre T d e p m n W t hWL.1 hWL.2 hV).mp
        (mem_filter.mp h).1
      exact mem_sdiff.mpr ⟨ht,by simp [degreeGateVisitSelected,hm,hn]⟩
    · intro h
      obtain ⟨q,hq,he⟩ := mem_image.mp h
      obtain ⟨hW,hq'⟩ := Prod.mk.inj he
      subst Z
      subst q
      have hI := mem_sdiff.mp hq
      have hAvoid : ¬(DegreeGateClockCone (W,t) m ∨ DegreeGateClockCone (W,t) n) :=
        fun h=>hI.2 (mem_filter.mpr ⟨hI.1,h⟩)
      exact mem_filter.mpr ⟨(degree_gate_visit_law_fibre T d e p m n W t hWL.1 hWL.2 hV).mpr
        ⟨hI.1,fun h=>hAvoid (Or.inl h),fun h=>hAvoid (Or.inr h)⟩,rfl⟩
  rw [hI,Finset.prod_image (fun _ _ _ _ h=>congrArg Prod.snd h)]

theorem degree_gate_mixed_off_weight_calibrated (T : Finset Offer) (d : ℕ) (e : Edge)
    (p : Option Offer) (m n : DegreeGateWordOffer) (hm : m∈degreeGateDirectRoster T d e p)
    (hn : n∈degreeGateDirectRoster T d e p) (F : DegreeGateWord→Offer→ℝ)
    (C : DegreeGateWordOffer→ℝ) (s H : ℝ) (Q : ℝ→ℝ)
    :
    let U := degreeGateDirectRoster T d e p
    let O := degreeGateMixedOff U e m n
    let V := degreeGateVisitWords U e m n
    let P := degreeGatePositiveSelected U m n
    (∀ W∈V,0≤∏ t∈degreeGateFirstOffers T (degreeGateWordEnd e W) (degreeGateWordLast p W)\
      degreeGateVisitSelected T e p m n W,F W t) →
    (∀ W∈V,(∏ t∈degreeGateFirstOffers T (degreeGateWordEnd e W) (degreeGateWordLast p W)\
      degreeGateVisitSelected T e p m n W,F W t) ≤ H*Q (degreeGateIncoming C s W)) →
    (∏ a∈O,F a.1 a.2) ≤
      H^V.card * (Q s * ∏ a∈P,(Q (C a))^2) := by
  intro U O V P hF hR
  rw [degree_gate_mixed_off_weight_fibres T d e p m n hm hn F]
  refine (Finset.prod_le_prod₀ hF hR).trans_eq ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const]
  rw [degree_gate_visit_clock_weight T d e p m n C s Q]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

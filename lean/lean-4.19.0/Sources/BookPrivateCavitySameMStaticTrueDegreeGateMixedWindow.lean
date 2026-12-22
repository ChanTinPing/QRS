module

public import BookPrivateCavitySameMStaticTrueDegreeGateMixedWeight
public import BookPrivateCavitySameMStaticTrueDegreeGateNativeFiniteRow
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

theorem degree_gate_visit_clock_window (e : Edge) (M V : DegreeGateWord)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (hs : s∈Set.Icc 0 1)
    (hM : DegreeGatePositiveSpine C s M) (hV : DegreeGateSpineVisits e M V) :
    degreeGateIncoming C s V∈Set.Icc 0 1 := by
  induction M generalizing e C s V with
  | nil =>
    change V=[] at hV
    subst V
    exact hs
  | cons q M ih =>
    obtain ⟨t,r⟩ := q
    obtain ⟨hp,ht,hC⟩ := hM
    have ht' : C ([],t)∈Set.Icc 0 1 := ⟨hp.le,ht.trans hs.2⟩
    rcases hV with he|⟨y,_,he⟩|⟨W,he,hw⟩
    · subst V
      exact hs
    · subst V
      exact ht'
    · subst V
      exact ih r W _ _ ht' hC hw

theorem degree_gate_allowed_word_end_live (T : Finset Offer) (g : Graph)
    (hT : ∀ t∈T,Eligible g t) (e : Edge) (p : Option Offer) (W : DegreeGateWord)
    (he : e∈g) (hW : degreeGateAllowedWord T e p W) :
    degreeGateWordEnd e W∈g := by
  induction W generalizing e p with
  | nil => exact he
  | cons a W ih =>
    obtain ⟨t,r⟩ := a
    obtain ⟨ht,_,_,hr,_,hw⟩ := hW
    have hrg : r∈g := by
      have h := hT t ht
      simp [Offer.edges] at hr
      rcases hr with hr|hr|hr
      · exact hr.symm ▸ h.1
      · exact hr.symm ▸ h.2.1
      · exact hr.symm ▸ h.2.2
    change degreeGateWordEnd e ([(t,r)]++W)∈g
    rw [degree_gate_word_end_append]
    exact ih r (some t) hrg hw

theorem degree_gate_off_path_physical_omit (T : Finset Offer) (e : Edge) (p : Option Offer)
    (m n : DegreeGateWordOffer) (W : DegreeGateWord) :
    let K := degreeGateEdgeCatalog T
    let L := degreeGateWordLast p W
    let D := degreeGateVisitSelected T e p m n W ∪ L.toList.toFinset
    D.card≤3 ∧ degreeGateFirstOffers T (degreeGateWordEnd e W) L\
      degreeGateVisitSelected T e p m n W =
      K.offers (degreeGateWordEnd e W)\D := by
  intro K L D
  have hOne : L.toList.toFinset.card≤1 := by cases L <;> simp
  have hTwo := degree_gate_visit_selected_card T e p m n W
  constructor
  · exact (Finset.card_union_le _ _).trans (by omega)
  · ext q
    rw [←degree_gate_edge_catalog_first T _ L]
    change q∈(degreeGateEdgeCatalog T).privateOffers (degreeGateWordEnd e W) (degreeGateWordLast p W)\
        degreeGateVisitSelected T e p m n W ↔
      q∈(degreeGateEdgeCatalog T).offers (degreeGateWordEnd e W)\
        (degreeGateVisitSelected T e p m n W ∪ (degreeGateWordLast p W).toList.toFinset)
    cases hL : degreeGateWordLast p W with
    | none => simp [Catalog.privateOffers]
    | some a =>
      simp only [Catalog.privateOffers,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_union,Option.toList,
        List.toFinset_cons,List.toFinset_nil,insert_empty_eq,Finset.mem_singleton,not_or]
      tauto

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

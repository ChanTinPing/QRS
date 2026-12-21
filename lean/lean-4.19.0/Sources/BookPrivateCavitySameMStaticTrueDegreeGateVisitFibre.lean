module

public import BookPrivateCavitySameMStaticTrueDegreeGateVisitWeight
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess MeasureTheory
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_visit_words_exact (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (m n : DegreeGateWordOffer)
    (hm : m∈degreeGateDirectRoster T d e p) (hn : n∈degreeGateDirectRoster T d e p)
    (W : DegreeGateWord) :
    W∈degreeGateVisitWords (degreeGateDirectRoster T d e p) e m n ↔
      DegreeGateSpineVisits e m.1 W ∨ DegreeGateSpineVisits e n.1 W := by
  have hM := ((degree_gate_direct_roster_spec T d e p _ _).mp hm).1
  have hN := ((degree_gate_direct_roster_spec T d e p _ _).mp hn).1
  rw [degree_gate_visits_decompose T e p m.1 W hM,degree_gate_visits_decompose T e p n.1 W hN]
  constructor
  · intro h
    rcases mem_insert.mp h with h|h
    · exact Or.inl (Or.inl h)
    · obtain ⟨a,ha,hW⟩ := mem_biUnion.mp h
      exact ((mem_filter.mp ha).2).imp (fun h=>Or.inr ⟨a,h,hW⟩) (fun h=>Or.inr ⟨a,h,hW⟩)
  · rintro ((he|⟨a,ha,hW⟩)|(he|⟨a,ha,hW⟩))
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨a,mem_filter.mpr
        ⟨degree_gate_roster_ancestral T d e p m a hm ha,Or.inl ha⟩,hW⟩))
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert.mpr (Or.inr (mem_biUnion.mpr ⟨a,mem_filter.mpr
        ⟨degree_gate_roster_ancestral T d e p n a hn ha,Or.inr ha⟩,hW⟩))

theorem degree_gate_visits_legal (T : Finset Offer) (e : Edge) (p : Option Offer)
    (M W : DegreeGateWord) (hM : degreeGateAllowedWord T e p M)
    (hW : DegreeGateSpineVisits e M W) :
    degreeGateAllowedWord T e p W ∧ W.length≤M.length := by
  induction M generalizing e p W with
  | nil =>
    change W=[] at hW
    subst W
    exact ⟨trivial,le_rfl⟩
  | cons a M ih =>
    obtain ⟨t,r⟩ := a
    obtain ⟨hT,hP,hE,hr,hnr,hChild⟩ := hM
    rcases hW with he|⟨y,hy,he⟩|⟨L,he,hL⟩
    · subst W
      exact ⟨trivial,Nat.zero_le _⟩
    · subst W
      obtain ⟨hne,hY⟩ := mem_erase.mp hy
      exact ⟨⟨hT,hP,hE,List.mem_toFinset.mp hY,hne,trivial⟩,Nat.succ_le_succ (Nat.zero_le _)⟩
    · subst W
      obtain ⟨ha,hl⟩ := ih r (some t) L hChild hL
      exact ⟨⟨hT,hP,hE,hr,hnr,ha⟩,Nat.succ_le_succ hl⟩

theorem degree_gate_visit_law_fibre (T : Finset Offer) (d : ℕ) (e : Edge)
    (p : Option Offer) (m n : DegreeGateWordOffer) (W : DegreeGateWord) (t : Offer)
    (hW : degreeGateAllowedWord T e p W) (hL : W.length<d)
    (hVisit : DegreeGateSpineVisits e m.1 W ∨ DegreeGateSpineVisits e n.1 W) :
    ((W,t)∈degreeGateMixedOff (degreeGateDirectRoster T d e p) e m n) ↔
      t∈degreeGateFirstOffers T (degreeGateWordEnd e W) (degreeGateWordLast p W) ∧
        ¬DegreeGateClockCone (W,t) m ∧ ¬DegreeGateClockCone (W,t) n := by
  simp [degreeGateMixedOff,degreeGateFirstOffers,degree_gate_direct_roster_spec,
    DegreeGatePrivateWordOfferOK,hW,hL,hVisit,and_assoc]

theorem degree_gate_clock_cone_fibre_unique (W : DegreeGateWord) (t u : Offer) (m : DegreeGateWordOffer)
    (ht : DegreeGateClockCone (W,t) m) (hu : DegreeGateClockCone (W,u) m) : t=u := by
  rcases degree_gate_cone_common (W,t) (W,u) m ht hu with h|h|h
  · exact congrArg Prod.snd h
  all_goals
    obtain ⟨r,L,hL⟩ := h
    have h := congrArg List.length hL
    simp at h

def degreeGateVisitSelected (T : Finset Offer) (e : Edge) (p : Option Offer)
    (m n : DegreeGateWordOffer) (W : DegreeGateWord) : Finset Offer :=
  (degreeGateFirstOffers T (degreeGateWordEnd e W) (degreeGateWordLast p W)).filter
    (fun q=>DegreeGateClockCone (W,q) m ∨ DegreeGateClockCone (W,q) n)

theorem degree_gate_visit_selected_card (T : Finset Offer) (e : Edge) (p : Option Offer)
    (m n : DegreeGateWordOffer) (W : DegreeGateWord) :
    (degreeGateVisitSelected T e p m n W).card≤2 := by
  let U := degreeGateFirstOffers T (degreeGateWordEnd e W) (degreeGateWordLast p W)
  have hOne (a : DegreeGateWordOffer) :
      (U.filter (fun q=>DegreeGateClockCone (W,q) a)).card≤1 := by
    apply Finset.card_le_one.mpr
    intro q hq r hr
    exact degree_gate_clock_cone_fibre_unique W q r a (mem_filter.mp hq).2 (mem_filter.mp hr).2
  have hEq : degreeGateVisitSelected T e p m n W =
      (U.filter (fun q=>DegreeGateClockCone (W,q) m)) ∪ (U.filter (fun q=>DegreeGateClockCone (W,q) n)) := by
    ext q
    simp [degreeGateVisitSelected,U,and_or_left]
  rw [hEq]
  exact Finset.card_union_le _ _ |>.trans (by have hm := hOne m; have hn := hOne n; omega)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

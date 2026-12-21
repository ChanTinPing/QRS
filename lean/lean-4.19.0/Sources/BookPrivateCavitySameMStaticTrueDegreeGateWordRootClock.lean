module

public import BookPrivateCavitySameMStaticTrueDegreeGatePrefixReplay
public import BookPrivateCavitySameMStaticTrueDegreeGateDirectRoster
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

abbrev DegreeGateWordOffer := DegreeGateWord×Offer

def degreeGateWordEnabled (e : Edge) (r : DegreeGateWord) (t : DegreeGateWordOffer) : Bool :=
  decide (r∉degreeGateOfferWordProfile e t.1 t.2)

def degreeGateWordNoStrike (e : Edge) (r : DegreeGateWord) (G : Finset DegreeGateWord) :
    List DegreeGateWordOffer → Prop
  | [] => True
  | t::A => let P := degreeGateOfferWordProfile e t.1 t.2
      ¬(r∈P ∧ P⊆G) ∧
        degreeGateWordNoStrike e r (if degreeGateWordEnabled e r t then degreeGateWordStep e G t else G) A

theorem degree_gate_wordscan_no_strike (e : Edge) (r : DegreeGateWord) (A : List DegreeGateWordOffer)
    (G : Finset DegreeGateWord) (hG : r∈G) :
    r∈degreeGateWordScan e A G ↔ degreeGateWordNoStrike e r G A := by
  induction A generalizing G with
  | nil => simpa [degreeGateWordNoStrike,degreeGateWordScan] using hG
  | cons t A ih =>
    let P := degreeGateOfferWordProfile e t.1 t.2
    change (r∈degreeGateWordScan e A (if P⊆G then G\P else G)) ↔
      (¬(r∈P ∧ P⊆G) ∧ degreeGateWordNoStrike e r
        (if decide (r∉P) then (if P⊆G then G\P else G) else G) A)
    by_cases hr : r∈P <;> by_cases hd : P⊆G
    · simp [hr,hd]
      intro he
      have hStep (u : DegreeGateWordOffer) (S : Finset DegreeGateWord) :
          degreeGateWordStep e S u⊆S := by unfold degreeGateWordStep; dsimp only; split; exact sdiff_subset; exact Subset.rfl
      have hSub (B : List DegreeGateWordOffer) (S : Finset DegreeGateWord) :
          degreeGateWordScan e B S⊆S := by
        induction B generalizing S with
        | nil => exact Subset.rfl
        | cons w B ih' => exact (ih' (degreeGateWordStep e S w)).trans (hStep w S)
      exact (mem_sdiff.mp (hSub A (G\P) he)).2 hr
    · simpa [hr,hd] using ih G hG
    · simpa [hr,hd] using ih (G\P) (mem_sdiff.mpr ⟨hG,hr⟩)
    · simpa [hr,hd] using ih G hG

theorem degree_gate_wordscan_no_strike_iff_slots (e : Edge) (r : DegreeGateWord) (A : List DegreeGateWordOffer)
    (G : Finset DegreeGateWord) :
    degreeGateWordNoStrike e r G A ↔
      ∀ k t, A[k]?=some t →
        ¬(r∈degreeGateOfferWordProfile e t.1 t.2 ∧
          degreeGateOfferWordProfile e t.1 t.2 ⊆
            degreeGateWordScan e ((A.take k).filter (degreeGateWordEnabled e r)) G) := by
  induction A generalizing G with
  | nil => simp [degreeGateWordNoStrike]
  | cons t A ih =>
    simp only [degreeGateWordNoStrike,ih]
    constructor
    · intro H k q hq
      cases k with
      | zero =>
        have ht : t=q := by simpa using hq
        subst q
        exact H.1
      | succ k =>
        specialize H
        by_cases h : degreeGateWordEnabled e r t=true
        · simpa [List.take_succ_cons,List.filter_cons,h,degreeGateWordScan,List.foldl_cons] using
            H.2 k q hq
        · simpa [List.take_succ_cons,List.filter_cons,h] using H.2 k q hq
    · intro H
      refine ⟨H 0 t rfl,?_⟩
      intro k q hq
      have hh := H (k+1) q hq
      by_cases h : degreeGateWordEnabled e r t=true
      · simpa [List.take_succ_cons,List.filter_cons,h,degreeGateWordScan,List.foldl_cons] using hh
      · simpa [List.take_succ_cons,List.filter_cons,h] using hh

theorem degree_gate_profile_root_iff (e : Edge) (t : DegreeGateWordOffer) :
    []∈degreeGateOfferWordProfile e t.1 t.2 ↔ t.1=[] := by
  simp [degreeGateOfferWordProfile]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import BookPrivateCavitySameMStaticTrueDegreeGateTwoSpines
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def degreeGateIncoming (C : DegreeGateWordOffer→ℝ) (s : ℝ) : DegreeGateWord→ℝ
  | [] => s
  | (t,r)::W => degreeGateIncoming (C∘degreeGatePrependCandidate [(t,r)]) (C ([],t)) W

def DegreeGateSpineVisits : Edge→DegreeGateWord→DegreeGateWord→Prop
  | _,[],V => V=[]
  | e,(t,r)::W,V =>
    V=[] ∨ (∃ y∈degreeGateFirstChildren e t,V=[(t,y)]) ∨
      (∃ L, V=(t,r)::L ∧ DegreeGateSpineVisits r W L)

theorem degree_gate_spine_ancestor_or_sibling_time
    (T : Finset Offer) (d : ℕ) (e : Edge) (C D : DegreeGateWordOffer→ℝ)
    (s : ℝ) (m : DegreeGateWordOffer) (V : DegreeGateWord)
    (hClock : ∀ z,D z=C z ∨ D z=0)
    (hM : degreeGateOneSpine T d e D s m)
    (hV : DegreeGateSpineVisits e m.1 V) :
    degreeGateIncoming D s V=degreeGateIncoming C s V := by
  induction d generalizing e C D s m V with
  | zero => exact False.elim hM
  | succ d ih =>
    rcases m with ⟨W,t⟩
    cases W with
    | nil =>
      change V=[] at hV
      subst V
      rfl
    | cons q W =>
      obtain ⟨u,r⟩ := q
      change 0<D ([],u) ∧ D ([],u)≤s ∧ _ ∧ _ at hM
      have hEq : D ([],u)=C ([],u) := (hClock ([],u)).resolve_right hM.1.ne'
      rcases hV with h|⟨y,_,h⟩|⟨L,h,hl⟩
      · subst V
        rfl
      · subst V
        exact hEq
      · subst V
        change degreeGateIncoming (D∘degreeGatePrependCandidate [(u,r)]) (D ([],u)) L =
          degreeGateIncoming (C∘degreeGatePrependCandidate [(u,r)]) (C ([],u)) L
        rw [←hEq]
        exact ih r _ _ _ (W,t) L (fun z=>hClock _) hM.2.2.2 hl

theorem degree_gate_prepend_clock_cone (L : DegreeGateWord) (p q : DegreeGateWordOffer)
    (h : DegreeGateClockCone p q) :
    DegreeGateClockCone (degreeGatePrependCandidate L p) (degreeGatePrependCandidate L q) := by
  rcases h with h|⟨r,W,h⟩
  · exact Or.inl (congrArg _ h)
  · apply Or.inr
    refine ⟨r,W,?_⟩
    change ((L++p.1)++[(p.2,r)])++W=L++q.1
    simp only [List.append_assoc] at h ⊢
    rw [h]

theorem degree_gate_root_below_clock_cone (e : Edge) (t : Offer) (q : DegreeGateWordOffer)
    (h : DegreeGateBelowCandidate e t q) : DegreeGateClockCone ([],t) q := by
  rcases h with h|⟨r,_,h⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨r,h⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

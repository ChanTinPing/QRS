module

public import BookPrivateCavitySameMStaticTrueDegreeGateSpineRoster
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess MeasureTheory
open scoped Classical
noncomputable section

def DegreeGatePositiveSpine (C : DegreeGateWordOffer→ℝ) (s : ℝ) : DegreeGateWord→Prop
  | []=>True
  | (u,r)::W=>0<C ([],u) ∧ C ([],u)≤s ∧
      DegreeGatePositiveSpine (C∘degreeGatePrependCandidate [(u,r)]) (C ([],u)) W

theorem degree_gate_positive_spine_real (T : Finset Offer) (d : ℕ)
    (e : Edge) (C D : DegreeGateWordOffer→ℝ) (s : ℝ) (m : DegreeGateWordOffer)
    (H : ∀ z,D z=C z ∨ D z=0) (h : degreeGateOneSpine T d e D s m) :
    DegreeGatePositiveSpine C s m.1 := by
  induction d generalizing e C D s m with
  | zero => exact False.elim h
  | succ d ih =>
    rcases m with ⟨W,t⟩
    cases W with
    | nil => trivial
    | cons q W =>
      obtain ⟨u,r⟩ := q
      change 0<D ([],u) ∧ D ([],u)≤s ∧ _ ∧ _ at h
      have hEq := (H ([],u)).resolve_right h.1.ne'
      change 0<C ([],u) ∧ C ([],u)≤s ∧ _
      rw [←hEq]
      exact ⟨h.1,h.2.1,ih r _ _ _ (W,t) (fun z=>H _) h.2.2.2⟩

theorem degree_gate_incoming_clocks_eq (C D : DegreeGateWordOffer→ℝ) (s : ℝ) (W : DegreeGateWord)
    (h : ∀ z,DegreeGateStrictCone z W→C z=D z) :
    degreeGateIncoming C s W=degreeGateIncoming D s W := by
  induction W generalizing C D s with
  | nil => rfl
  | cons q W ih =>
    obtain ⟨u,r⟩ := q
    have h0 : C ([],u)=D ([],u) := h _ ⟨r,List.prefix_append [(u,r)] W⟩
    unfold degreeGateIncoming
    rw [h0]
    apply ih
    intro z hz
    obtain ⟨y,L,hL⟩ := hz
    apply h
    exact ⟨y,L,congrArg (List.cons (u,r)) hL⟩

theorem degree_gate_positive_spine_congr (C D : DegreeGateWordOffer→ℝ) (s : ℝ) (W : DegreeGateWord)
    (h : ∀ z,DegreeGateStrictCone z W→C z=D z) :
    DegreeGatePositiveSpine C s W ↔ DegreeGatePositiveSpine D s W := by
  induction W generalizing C D s with
  | nil => rfl
  | cons q W ih =>
    obtain ⟨u,r⟩ := q
    have h0 : C ([],u)=D ([],u) := h _ ⟨r,List.prefix_append [(u,r)] W⟩
    unfold DegreeGatePositiveSpine
    rw [h0]
    apply and_congr Iff.rfl
    apply and_congr Iff.rfl
    apply ih
    intro z hz
    obtain ⟨y,L,hL⟩ := hz
    apply h
    exact ⟨y,L,congrArg (List.cons (u,r)) hL⟩

theorem degree_gate_incoming_measurable {X : Type*} [MeasurableSpace X]
    (C : X→DegreeGateWordOffer→ℝ) (s : X→ℝ) (W : DegreeGateWord)
    (hC : ∀ q,Measurable (fun x=>C x q)) (hs : Measurable s) :
    Measurable (fun x=>degreeGateIncoming (C x) (s x) W) := by
  induction W generalizing C s with
  | nil => exact hs
  | cons q W ih =>
    obtain ⟨u,r⟩ := q
    exact ih (fun x=>C x∘degreeGatePrependCandidate [(u,r)]) (fun x=>C x ([],u))
      (fun z=>hC _) (hC _)

theorem degree_gate_positive_spine_measurable {X : Type*} [MeasurableSpace X]
    (C : X→DegreeGateWordOffer→ℝ) (s : X→ℝ) (W : DegreeGateWord)
    (hC : ∀ q,Measurable (fun x=>C x q)) (hs : Measurable s) :
    MeasurableSet {x | DegreeGatePositiveSpine (C x) (s x) W} := by
  induction W generalizing C s with
  | nil => simp [DegreeGatePositiveSpine]
  | cons q W ih =>
    obtain ⟨u,r⟩ := q
    exact (measurableSet_lt measurable_const (hC ([],u))).inter
      ((measurableSet_le (hC ([],u)) hs).inter
      (ih (fun x=>C x∘degreeGatePrependCandidate [(u,r)]) _ (fun z=>hC _) (hC _)))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import BookPrivateCavitySameMStaticTrueDegreeGateAncestorIndex
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def DegreeGateSharedIndex (A B : DegreeGateWord) (i : ℕ) : Prop :=
  ∃ (hA : i<A.length) (hB : i<B.length),
    degreeGateAncestorAt A ⟨i,hA⟩ = degreeGateAncestorAt B ⟨i,hB⟩

theorem degree_gate_shared_index_mono (A B : DegreeGateWord) (i j : ℕ)
    (hij : i<j) (h : DegreeGateSharedIndex A B j) :
    DegreeGateSharedIndex A B i := by
  obtain ⟨ha,hb,he⟩ := h
  exact ⟨hij.trans ha,hij.trans hb,
    (degree_gate_common_ancestor_indices A B ⟨j,ha⟩ ⟨j,hb⟩ he).2
      ⟨i,hij.trans ha⟩ ⟨i,hij.trans hb⟩ rfl hij⟩

theorem degree_gate_shared_has_cut (A B : DegreeGateWord) :
    ∃ k, k≤A.length ∧ k≤B.length ∧ ∀ i,DegreeGateSharedIndex A B i ↔ i<k := by
  have hx : ∃ i,¬DegreeGateSharedIndex A B i := ⟨A.length,fun ⟨h,_,_⟩=>Nat.lt_irrefl _ h⟩
  let k := Nat.find hx
  have hk := Nat.find_spec hx
  have hb : k≤B.length := Nat.find_min' hx (fun ⟨_,h,_⟩=>Nat.lt_irrefl _ h)
  have ha : k≤A.length := Nat.find_min' hx (fun ⟨h,_,_⟩=>Nat.lt_irrefl _ h)
  refine ⟨k,ha,hb,fun i=>⟨?_,?_⟩⟩
  · intro h
    rcases lt_trichotomy i k with h|h'|h'
    · exact h
    · exact False.elim (hk (show DegreeGateSharedIndex A B k from h' ▸ h))
    · exact False.elim (hk (degree_gate_shared_index_mono A B _ _ h' h))
  · intro h
    exact not_not.mp (Nat.find_min hx h)

theorem degree_gate_spine_priority_antitone (C : DegreeGateWordOffer→ℝ) (s : ℝ)
    (W : DegreeGateWord) (hW : DegreeGatePositiveSpine C s W) :
    Antitone (fun i : Fin W.length=>C (degreeGateAncestorAt W i)) ∧
      (∀ i : Fin W.length,C (degreeGateAncestorAt W i)≤s) := by
  induction W generalizing C s with
  | nil =>
    constructor
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  | cons a W ih =>
    obtain ⟨t,r⟩ := a
    have h : ∀ i : Fin W.length,
        degreeGateAncestorAt ((t,r)::W) i.succ =
          degreeGatePrependCandidate [(t,r)] (degreeGateAncestorAt W i) := by
      intro i
      rw [degreeGateAncestorAt,degreeGateAncestorAt]
      rfl
    obtain ⟨_,ht,hW⟩ := hW
    obtain ⟨hMono,hAll⟩ := ih (C∘degreeGatePrependCandidate [(t,r)]) (C ([],t)) hW
    constructor
    · intro i j
      induction i using Fin.cases <;> induction j using Fin.cases <;> intro hij
      · exact le_rfl
      · simp only [h]
        exact hAll _
      · exact False.elim (Nat.not_succ_le_zero _ hij)
      · simp only [h]
        exact hMono (Fin.succ_le_succ_iff.mp hij)
    · intro i
      refine Fin.cases ?_ (fun i=>?_) i
      · exact ht
      · rw [h]
        exact (hAll i).trans ht

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

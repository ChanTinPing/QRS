module

-- Source-only: convert the actual open exclusion to two ordered-index pair sums.
public import TrueFourCycleAdjacentOpenPhysicalWordDiscard
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped BigOperators Classical
noncomputable section

private theorem adjacent_sum_existence_le_sum_fibres {X I : Type*} [Fintype X] [Fintype I]
    (P : X→ℝ) (hP : ∀ x,0≤P x) (p : X→Prop) [DecidablePred p]
    (E : I→X→Prop) [∀ i,DecidablePred (E i)] (h : ∀ x,p x → ∃ i,E i x) :
    (∑ x,if p x then P x else 0) ≤ ∑ i,∑ x,if E i x then P x else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : p x
  · rw [ite_eq_left hx]
    obtain ⟨i,hi⟩ := h x hx
    exact (show P x=(if E i x then P x else 0) by rw [ite_eq_left hi]).le.trans
      (Finset.single_le_sum (f:=fun j=>if E j x then P x else 0) (fun j _=>ite_nonneg (hP x) le_rfl) (Finset.mem_univ i))
  · rw [ite_eq_right hx]
    exact Finset.sum_nonneg (fun j _=>ite_nonneg (hP x) le_rfl)

theorem adjacent_open_physical_bad_pair_sum
    (g : Graph) (v : GraphVertex g) {L a c : ℕ}
    (P : AdjacentEndpointFunctions g v L a c→ℝ) (hP : ∀ x,0≤P x) :
    let X := AdjacentEndpointFunctions g v L a c
    let repeatAt (i j : Fin (L+1)) (x : X) := i<j ∧ x.val i=x.val j
    let chordAt (i j : Fin (L+1)) (x : X) :=
      Function.Injective x.val ∧ i.val+1<j.val ∧ ¬(i.val=0 ∧ j.val=L) ∧
        edge (offEndpoint v.val (x.val i).val.val)
          (offEndpoint v.val (x.val j).val.val)∈g.toFinset
    (∑ x,if ¬Function.Injective x.val then P x else 0) +
      (∑ x,if Function.Injective x.val ∧ adjacentEndpointProperChord x then P x else 0) ≤
      ∑ i : Fin (L+1),∑ j : Fin (L+1),
        ((∑ x,if repeatAt i j x then P x else 0) +
          (∑ x,if chordAt i j x then P x else 0)) := by
  classical
  intro X repeatAt chordAt
  have hRepeat (x : X) : (¬Function.Injective x.val) ↔ ∃ p : Fin (L+1)×Fin (L+1),
      repeatAt p.1 p.2 x := by
    constructor
    · intro hx
      by_contra hMiss
      apply hx
      intro i j hEq
      rcases lt_trichotomy i j with h|h|h
      · exact (hMiss ⟨(i,j),h,hEq⟩).elim
      · exact h
      · exact (hMiss ⟨(j,i),h,hEq.symm⟩).elim
    · rintro ⟨p,h,hEq⟩ hInj
      exact h.ne (hInj hEq)
  have hChord (x : X) : (Function.Injective x.val ∧ adjacentEndpointProperChord x) ↔ ∃ p : Fin (L+1)×Fin (L+1),
      chordAt p.1 p.2 x := by
    constructor
    · rintro ⟨hI,⟨i,j,h⟩⟩
      exact ⟨(i,j),hI,h⟩
    · rintro ⟨⟨i,j⟩,hI,h⟩
      exact ⟨hI,⟨i,j,h⟩⟩
  have h₁ := adjacent_sum_existence_le_sum_fibres P hP (fun x=>¬Function.Injective x.val)
    (fun p : Fin (L+1)×Fin (L+1)=>repeatAt p.1 p.2) (fun x=>(hRepeat x).mp)
  have h₂ := adjacent_sum_existence_le_sum_fibres P hP
    (fun x=>Function.Injective x.val ∧ adjacentEndpointProperChord x)
    (fun p : Fin (L+1)×Fin (L+1)=>chordAt p.1 p.2) (fun x=>(hChord x).mp)
  simpa only [Fintype.sum_prod_type,←Finset.sum_add_distrib] using add_le_add h₁ h₂

/-- At most (L+1)^2 ordered index pairs are paid. The relevant physical
letter may differ for repeat and chord; both still pay one small bill
at that nominated position and no positive cost is enacted for no-rim. -/
theorem adjacent_open_physical_bad_pair_uniform
    (g : Graph) (v : GraphVertex g) {L a c : ℕ}
    (P : AdjacentEndpointFunctions g v L a c→ℝ) (hP : ∀ x,0≤P x)
    (R C : ℝ)
    (hR : ∀ i j : Fin (L+1),
      (∑ x,if i<j ∧ x.val i=x.val j then P x else 0)≤R)
    (hC : ∀ i j : Fin (L+1),
      (∑ x,if Function.Injective x.val ∧ i.val+1<j.val ∧ ¬(i.val=0 ∧ j.val=L) ∧
        edge (offEndpoint v.val (x.val i).val.val)
          (offEndpoint v.val (x.val j).val.val)∈g.toFinset then P x else 0)≤C) :
    (∑ x,if ¬Function.Injective x.val then P x else 0) +
      (∑ x,if Function.Injective x.val ∧ adjacentEndpointProperChord x then P x else 0)≤
      ((L+1:ℕ):ℝ)^2*(R+C) := by
  classical
  have h := adjacent_open_physical_bad_pair_sum g v P hP
  dsimp only at h
  refine h.trans ((Finset.sum_le_sum (fun i _=>Finset.sum_le_sum
    (fun j _=>add_le_add (hR i j) (hC i j)))).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

#print axioms adjacent_open_physical_bad_pair_uniform
end
end JSP960.TrueFourCycle

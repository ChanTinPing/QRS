module

public import TrueFourCycleRestoreMaskTerminal
public import TrueFourCycleRestoreCleanScoreCompare
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival.ChronologicalScan JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity.SameM
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 650000 in
theorem restore_one_diag_pathwise_packed_exact
    {n : ℕ} (a b c d : Fin n) (g : Graph) (L : List Offer) (prio : Offer→ℝ)
    (hDistinct : distinctCycle a b c d)
    (hSorted : L.Pairwise (fun T U=>prio T<prio U)) (hTime : ∀ T∈L,prio T<1)
    (T U : Offer) (hT : faceVerts T={a.val,b.val,c.val}) (hU : faceVerts U={a.val,c.val,d.val})
    (hNe : prio T≠prio U)
    (hOnly : ∀ A∈L,nativeRimInternal a b c d A=true ↔ A=T ∨ A=U)
    (q : ℝ) (live : Fin 4→Bool) (life : Fin 4→ℝ) (chord : ℝ)
    (_hLive : ∀ i,live i=true ↔ nativeRimEdges a b c d i∈g)
    (hForce : ∀ e : Edge,
      (e∈T.edges ∨ e∈U.edges ∨ e∈Set.range (nativeRimEdges a b c d)) →
      ∀ t≤(1:ℝ),untouched g L prio e t ↔
        restoreForceSafe (nativeRimInternal a b c d) g L prio {e} t ∧
          untouched g (restoreExterior (nativeRimInternal a b c d) L) prio e t)
    (hTRead : T∈L →
      ((∀ e∈T.edges,untouched g (restoreExterior (nativeRimInternal a b c d) L) prio e (prio T)) ↔
        prio T<life 0 ∧ prio T<life 1 ∧ prio T<chord))
    (hURead : U∈L →
      ((∀ e∈U.edges,untouched g (restoreExterior (nativeRimInternal a b c d) L) prio e (prio U)) ↔
        prio U<life 2 ∧ prio U<life 3 ∧ prio U<chord))
    (hRead : ∀ i,untouched g (restoreExterior (nativeRimInternal a b c d) L) prio
      (nativeRimEdges a b c d i) 1 ↔ live i=true ∧ 1<life i) :
    restoreLiteralOrderScore g q a b c d L =
      restorePackedRimScore q live life chord (prio T) (prio U) (decide (T∈L)) (decide (U∈L)) := by
  let off := nativeRimInternal a b c d
  let e := nativeRimEdges a b c d
  let G := T∈L ∧ ∀ f∈T.edges,untouched g (restoreExterior off L) prio f (prio T)
  let H := U∈L ∧ ∀ f∈U.edges,untouched g (restoreExterior off L) prio f (prio U)
  have hG : decide G=(decide (T∈L) && decide (prio T<life 0 ∧ prio T<life 1 ∧ prio T<chord)) := by
    by_cases h : T∈L
    · simp only [G,h,true_and,decide_true,Bool.true_and]
      exact Bool.decide_congr (hTRead h)
    · simp [G,h]
  have hH : decide H=(decide (U∈L) && decide (prio U<life 2 ∧ prio U<life 3 ∧ prio U<chord)) := by
    by_cases h : U∈L
    · simp only [H,h,true_and,decide_true,Bool.true_and]
      exact Bool.decide_congr (hURead h)
    · simp [H,h]
  have hAC : a.val≠c.val := fun h=>hDistinct.2.1 (Fin.ext h)
  have hShare : ∃ e∈T.edges,e∈U.edges := by
    refine ⟨edge a.val c.val,mem_faceEdges.mp (edge_mem_faceEdges_iff.mpr ⟨?_,?_,hAC⟩),
      mem_faceEdges.mp (edge_mem_faceEdges_iff.mpr ⟨?_,?_,hAC⟩)⟩ <;> simp [hT,hU]
  have hAt (A : Offer) (hA : A∈L) (hEq : A=T ∨ A=U) (f : Edge) (hf : f∈A.edges) :=
    hForce f (hEq.elim (fun h=>Or.inl (h ▸ hf)) (fun h=>Or.inr (Or.inl (h ▸ hf)))) (prio A) (hTime A hA).le
  obtain ⟨hW₁,hW₂⟩ := restore_sparse_two_gate_actual_winner off g L prio hSorted T U hOnly hNe hShare hAt
  obtain ⟨hS,hR⟩ := restore_single_diag_face_rim_slots a b c d hDistinct T U hT hU
  have hScore := restore_multi_mask_terminal_score off g L prio 1 hTime T U hOnly e q
    ((hS 0).mpr (by decide)) ((hS 1).mpr (by decide)) ((hS 2).not.mpr (by decide))
    ((hS 3).not.mpr (by decide)) ((hR 0).not.mpr (by decide)) ((hR 1).not.mpr (by decide))
    ((hR 2).mpr (by decide)) ((hR 3).mpr (by decide))
    (fun i=>hForce (e i) (Or.inr (Or.inr ⟨i,rfl⟩)) 1 le_rfl)
  have hOffTime : ∀ A∈restoreExterior off L,prio A<1 :=
    fun A ha=>hTime A ((restore_mem_exterior off L A).mp ha).1
  let X (i : Fin 4) := bit (decide (e i∈(scan g (restoreExterior off L)).1))
  have hX (i : Fin 4) : X i=bit (live i && decide (1<life i)) := by
    have hR := hRead i
    unfold ChronologicalScan.untouched at hR
    rw [restore_prior_eq_full _ _ _ hOffTime] at hR
    change bit (decide (e i∈(scan g (restoreExterior off L)).1))=_
    rw [Bool.decide_congr hR,Bool.decide_and]
    cases hb : live i <;> simp [hb]
  change restoreLiteralOrderScore g q a b c d L =
    restoreRimTwoIncrement q _ _ _ _ _ _ _
  change restoreLiteralOrderScore g q a b c d L =
    restoreRimTwoScore q (X 0) (X 1) (X 2) (X 3)
      (decide (accepted g L T)) (decide (accepted g L U)) -
    restoreRimTwoScore q (X 0) (X 1) (X 2) (X 3) false false at hScore
  rw [hScore,hW₁,hW₂,hG,hH,hX 0,hX 1,hX 2,hX 3]
  rfl

end
end JSP960.TrueFourCycle

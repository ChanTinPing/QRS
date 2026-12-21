module

public import TrueFourCycleEffectivePhysicalStarGeometry
public import BookPrivateCavitySameMStaticTrueDegreeGateHostStrongPrefixGuard
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def effectiveProxyTripleTips (n : ℕ) (g : Graph) (a b c : Fin n) : Finset (Fin n) :=
  univ.filter fun x=> x≠a ∧ x≠b ∧ x≠c ∧
    canonicalEdge a.val x.val∈g ∧ canonicalEdge b.val x.val∈g ∧ canonicalEdge c.val x.val∈g

set_option maxHeartbeats 3300000 in
theorem effective_proxy_no_triple_large_tips (n r : ℕ) (g : Graph) (a b c : Fin n)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) (h : ¬degreeGateTripleLarge n r g) :
    (effectiveProxyTripleTips n g a b c).card<r := by
  apply lt_of_not_ge
  intro H
  let S := effectiveProxyTripleTips n g a b c
  obtain ⟨T,hTS,hT⟩ := Finset.exists_subset_card_eq H
  let e : Fin r ≃ ↥T := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hT])
  let hd : Fin 3→Fin n := ![a,b,c]
  let tl : Fin r→Fin n := fun j=>(e j).val
  have hi₁ : Function.Injective hd := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [hd]
  have hi₂ : Function.Injective tl := fun i j h=>e.injective (Subtype.ext h)
  have hr (j : Fin r) : tl j≠a ∧ tl j≠b ∧ tl j≠c ∧
    canonicalEdge a.val (tl j).val∈g ∧ canonicalEdge b.val (tl j).val∈g ∧
    canonicalEdge c.val (tl j).val∈g := by
    have hMem : tl j∈S := hTS (e j).property
    exact (Finset.mem_filter.mp hMem).2
  have hneq (i : Fin 3) (j : Fin r) : hd i≠tl j := by
    have H := hr j
    fin_cases i
    · exact H.1.symm
    · exact H.2.1.symm
    · exact H.2.2.1.symm
  let F' : Fin 3⊕Fin r→Fin n := Sum.elim hd tl
  have hF' : Function.Injective F' := by
    rintro (i|i) (j|j) H
    · exact congrArg Sum.inl (hi₁ H)
    · exact False.elim (hneq i j H)
    · exact False.elim (hneq j i H.symm)
    · exact congrArg Sum.inr (hi₂ H)
  let F : Fin (r+3)→Fin n := fun k=>F' (finSumFinEquiv.symm (Fin.cast (Nat.add_comm r 3) k))
  apply h
  refine ⟨F,hF'.comp (finSumFinEquiv.symm.injective.comp (Fin.cast_injective _)),?_⟩
  intro i j
  have hLeft : Fin.cast (Nat.add_comm r 3) (⟨i.val,by have := i.isLt; omega⟩ : Fin (r+3)) =
    Fin.castAdd r i := by ext; rfl
  have hRight : Fin.cast (Nat.add_comm r 3) (⟨j.val+3,by have := j.isLt; omega⟩ : Fin (r+3)) =
    Fin.natAdd 3 j := by ext; simp [Nat.add_comm]
  have Ha : finSumFinEquiv.symm (Fin.castAdd r i)=Sum.inl i := by
    simp only [Equiv.symm_apply_eq,finSumFinEquiv_apply_left]
  have Hb : finSumFinEquiv.symm (Fin.natAdd 3 j)=Sum.inr j := by
    simp only [Equiv.symm_apply_eq,finSumFinEquiv_apply_right]
  change canonicalEdge (F _).val (F _).val∈g
  simp only [F,hLeft,hRight,Ha,Hb,F',Sum.elim_inl,Sum.elim_inr]
  have H := hr j
  fin_cases i <;> simp [hd,H.2.2.2.1,H.2.2.2.2.1,H.2.2.2.2.2]

#print axioms effective_proxy_no_triple_large_tips
end
end JSP960.TrueFourCycle

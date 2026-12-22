module

-- Source only. The positional and canonical positive bills are exactly equal.
public import TrueFourCycleAdjacentOpenTrimScalar
public import TrueFourCycleEffectiveSignedResourceProxyPathMixedPhysicalWordBill
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section

theorem adjacent_open_positive_probe_bill_exact {L : ℕ}
    (ν : EffectivePathLifeKey L→Measure ℝ) (t s : ℝ) :
    let μ := fun _ : Fin L=>clockMeasure
    adjacentOpenPositiveProbeMass ν t s =
      effectiveProxyPositiveMainBill μ ν t s+effectiveProxyIndepOverlapBill μ ν t s := by
  intro μ
  let J (k l : ℕ) := effectiveProxyProbeProbability μ ν k l t s
  have hSep (k l : Fin (L+1)) :
      (if k.val+l.val=L ∨ k.val+l.val=L+1 then J k.val l.val else 0)=
      (if k.val+l.val=L then J k.val l.val else 0)+
      (if k.val+l.val=L+1 then J k.val l.val else 0) := by
    by_cases h : k.val+l.val=L
    · have h' : k.val+l.val≠L+1 := by omega
      rw [ite_eq_left (Or.inl h), ite_eq_left h, ite_eq_right h', add_zero]
    · simp only [h,false_or,ite_false,zero_add]
  have hSpoke (k : Fin (L+1)) :
      (∑ l : Fin (L+1),if k.val+l.val=L then J k.val l.val else 0)=J k.val (L-k.val) := by
    let l : Fin (L+1) := ⟨L-k.val,by omega⟩
    rw [sum_eq_single l]
    · rw [ite_eq_left (by dsimp only [l];have := k.isLt;omega)]
    · intro j _ h
      rw [ite_eq_right]
      intro hj
      apply h
      apply Fin.ext
      dsimp only [l]
      omega
    · simp
  have hFace (k : Fin L) :
      (∑ l : Fin (L+1),if k.succ.val+l.val=L+1 then J k.succ.val l.val else 0)=
        J (k.val+1) (k.rev.val+1) := by
    let l : Fin (L+1) := k.rev.succ
    have hl : k.succ.val+l.val=L+1 := by
      have hk := k.isLt
      dsimp only [l]
      rw [Fin.val_succ,Fin.val_succ,Fin.val_rev]
      omega
    rw [sum_eq_single l]
    · rw [ite_eq_left hl]
      rfl
    · intro j _ h
      rw [ite_eq_right]
      intro hj
      apply h
      apply Fin.ext
      omega
    · simp
  have hFaces : (∑ k : Fin (L+1),∑ l : Fin (L+1),
      if k.val+l.val=L+1 then J k.val l.val else 0)=∑ k : Fin L,J (k.val+1) (k.rev.val+1) := by
    rw [Fin.sum_univ_succ]
    have h0 (l : Fin (L+1)) : ¬(0:Fin (L+1)).val+l.val=L+1 := by have := l.isLt; simp only [Fin.val_zero,zero_add];omega
    simp only [h0,ite_false,sum_const_zero,zero_add]
    exact sum_congr rfl (fun k _=>hFace k)
  let R := effectiveProxyIndepOverlapBill μ ν t s
  have hL : adjacentOpenPositiveProbeMass ν t s =
      (∑ k : Fin (L+1),∑ l : Fin (L+1),if k.val+l.val=L ∨ k.val+l.val=L+1
        then J k.val l.val else 0)+R := by
    unfold adjacentOpenPositiveProbeMass R effectiveProxyIndepOverlapBill
    simp only [sum_add_distrib]
    rfl
  rw [hL]
  simp_rw [hSep,sum_add_distrib,hSpoke,hFaces]
  rfl

/-- Consequently, physical absent links are exactly zero and each
retained common word costs a polynomial in L and U times D⁻ᴸ,
without applying a positive estimate to the signed grouping. -/
theorem adjacent_open_common_short_physical_positive
    {g : Graph} (u : GraphVertex g) {D U κ : ℝ}
    (hD : 1≤D) (hU : 0≤U) (hκ : 1≤κ)
    (L : ℕ) (hL : 0<L) (hκL : κ^(2*L+1:ℕ)≤2)
    (ht : effectiveLinkPhysicalTime D U∈Icc (0:ℝ) 1)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (hQ : ∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (law e) t≤κ*effectiveProxySafeProfile D t)
    (w : Fin (L+1)→effectivePhysicalSpoke g u) :
    let ν := effectiveLabelPathLifetimes w (fun i=>law i.val) (effectiveProxyFullRimLaw g u law)
    let t := effectiveLinkPhysicalTime D U
    let F := adjacentOpenPositiveProbeMass ν t t
    F≤(((L+1:ℕ):ℝ)*(2*(U+U+U*U))+(L:ℝ)*(2*U)+4*D⁻¹)*(D⁻¹)^L ∧
    ((∃ j : Fin L,effectivePhysicalLink g u D (w j.castSucc) (w j.succ)=0)→F=0) := by
  intro ν t F
  have h := effective_proxy_mixed_physical_word_bill u hD hU hU hκ L hL hκL ht ht law hQ w
  dsimp only at h
  rw [min_self] at h
  have hEq : F=effectiveProxyPositiveMainBill (fun _=>clockMeasure) ν t t+
      effectiveProxyIndepOverlapBill (fun _=>clockMeasure) ν t t :=
    adjacent_open_positive_probe_bill_exact ν t t
  rw [hEq]
  exact ⟨(le_abs_self _).trans h.1,h.2⟩

#print axioms adjacent_open_positive_probe_bill_exact
#print axioms adjacent_open_common_short_physical_positive
end
end JSP960.TrueFourCycle

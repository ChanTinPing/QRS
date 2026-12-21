module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedChordGeneralBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- Every nonzero simple-but-noninduced correction at a physical
endpoint enters the actual chorded wheel count. Missing consecutive
links give zero via hZero, and missing closing links are zero by
the outside mask. No repeated-label term is part of this bill. -/
theorem effective_proxy_signed_chord_physical_fold
    {g : Graph} {D : ℝ} (hD : 0<D) (N k : ℕ)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (hVert : ∀ e∈g.toFinset,e.2<N)
    (F : ∀ u : GraphVertex g,(Fin (k+3)→effectivePhysicalSpoke g u)→ℝ)
    {B : ℝ} (hB : 0≤B)
    (hF : ∀ u w,|F u w|≤B)
    (hZero : ∀ u w,(∃ j : Fin (k+2),
      effectivePhysicalLink g u D (w j.castSucc) (w j.succ)=0)→F u w=0) :
    let L := k+2
    let I (u : GraphVertex g) := effectivePhysicalSpoke g u
    let A (u : GraphVertex g) := effectivePhysicalLink g u D
    (∑ u : GraphVertex g,∑ x : I u,∑ y : I u,(D*A u y x)*
      (∑ w : {w : Fin (L+1)→I u // w 0=x ∧ w (Fin.last L)=y},
        if Function.Injective w.val ∧ ¬effectiveProxyWordInduced u hSort w.val then |F u w.val| else 0))≤
      B*effectiveCountChordedWheels N k g := by
  classical
  intro L I A
  let W (u : GraphVertex g) := Fin (L+1)→I u
  let P (u : GraphVertex g) (xy : I u×I u) (w : W u) :=
    w 0=xy.1 ∧ w (Fin.last L)=xy.2 ∧ Function.Injective w ∧
      (∀ j : Fin L,A u (w j.castSucc) (w j.succ)≠0) ∧ A u xy.2 xy.1≠0 ∧
      ¬effectiveProxyWordInduced u hSort w
  let Z := Σ u : GraphVertex g,Σ xy : I u×I u,{w : W u // P u xy w}
  letI : ∀ u xy, Fintype {w : W u // P u xy w} := fun u xy => Fintype.ofFinite _
  let G (z : Z) := F z.1 z.2.2.val
  have hEq :
      (∑ u : GraphVertex g,∑ x : I u,∑ y : I u,(D*A u y x)*
        (∑ w : {w : W u // w 0=x ∧ w (Fin.last L)=y},
          if Function.Injective w.val ∧ ¬effectiveProxyWordInduced u hSort w.val then |F u w.val| else 0))=
      ∑ z : Z,|G z| := by
    simp only [Z,G,Fintype.sum_sigma,Fintype.sum_prod_type]
    refine sum_congr rfl fun u _=>sum_congr rfl fun x _=>sum_congr rfl fun y _=>?_
    rw [← Finset.sum_subtype (p:=P u (x,y)) (univ.filter (P u (x,y)))
          (fun w=>by simp only [Finset.mem_filter,Finset.mem_univ,true_and]) (fun w=>|F u w|),
        ← Finset.sum_subtype (p:=fun w : W u=>w 0=x ∧ w (Fin.last L)=y)
          (univ.filter fun w : W u=>w 0=x ∧ w (Fin.last L)=y)
          (fun w=>by simp only [Finset.mem_filter,Finset.mem_univ,true_and])
          (fun w=>if Function.Injective w ∧ ¬effectiveProxyWordInduced u hSort w then |F u w| else 0),
        Finset.sum_filter,Finset.sum_filter,mul_sum]
    refine sum_congr rfl fun w _=>?_
    have hMask : A u y x=0∨A u y x=D⁻¹ := by
      unfold A effectivePhysicalLink
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hClose : A u y x≠0→D*A u y x=1 := by
      intro hne
      rw [hMask.resolve_left hne,mul_inv_cancel₀ hD.ne']
    by_cases hC : A u y x=0
    · simp [P,hC]
    rw [hClose hC,one_mul]
    by_cases hR : ∀ j : Fin L,A u (w j.castSucc) (w j.succ)≠0
    · simp only [P,hC,hR,true_and,and_true,ne_eq,not_false_eq_true,forall_true_iff]
      by_cases hEnds : w 0=x ∧ w (Fin.last L)=y
      · simp only [hEnds.1,hEnds.2,true_and,if_true]
      · have hNo : ¬(w 0=x∧w (Fin.last L)=y∧
          Function.Injective w∧¬effectiveProxyWordInduced u hSort w) :=
          fun h=>hEnds ⟨h.1,h.2.1⟩
        simp only [hEnds,hNo,if_false]
    · have hMiss : ∃ j : Fin L,A u (w j.castSucc) (w j.succ)=0 := by
        push_neg at hR
        exact hR
      have hF0 := hZero u w hMiss
      simp only [hF0,abs_zero,ite_self]
  rw [hEq]
  refine le_trans (le_of_eq ?_) (effective_proxy_signed_chord_general_budget (D:=D) N k
    hSort hVert G B hB (fun z=>hF z.1 z.2.2.val))
  congr 2
  exact Subsingleton.elim _ _

#print axioms effective_proxy_signed_chord_physical_fold
end
end JSP960.TrueFourCycle

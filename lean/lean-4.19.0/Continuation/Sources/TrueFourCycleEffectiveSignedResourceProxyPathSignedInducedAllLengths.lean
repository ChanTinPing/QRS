module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeFiberRebaseFold
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedInducedMaskExact
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedSelectedPhysicalWord
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- The exact occupancy-mask simplification survives the complete
retained length sum *inside* the absolute value. This is the
pointwise-to-matrix seam: replacing it by a sum of absolute
length contributions would lose the main signed cancellation. -/
theorem effective_proxy_signed_induced_all_lengths
    {g : Graph} {D : ℝ} (u : GraphVertex g)
    (hSort : ∀ e∈g.toFinset,e.1<e.2)
    (S : Finset ℕ)
    (F : ∀ L : ℕ,(Fin (L-2+3)→effectivePhysicalSpoke g u)→ℝ)
    (hZero : ∀ L∈S,∀ w,(∃ j : Fin (L-2+2),
      effectivePhysicalLink g u D (w j.castSucc) (w j.succ)=0)→F L w=0) :
    let I := effectivePhysicalSpoke g u
    let A := effectivePhysicalLink g u D
    let V (x y : I) := ∑ L∈S,∑ w : EffectiveProxyOccupiedWordFibre (D:=D) (L-2) u x y hSort,F L w.val
    let W (x y : I) := ∑ L∈S,∑ w : {w : Fin (L-2+3)→I // w 0=x ∧ w (Fin.last (L-2+2))=y},
      if effectiveProxyWordInduced u hSort w.val then F L w.val else 0
    effectiveOccupiedAbs (fun x y=>D*A x y) V =
      effectiveOccupiedAbs (fun x y=>D*A x y) W := by
  classical
  intro I A V W
  unfold effectiveOccupiedAbs
  refine sum_congr rfl fun x _=>sum_congr rfl fun y _=>?_
  have hSym : A x y=A y x := effective_physical_link_symmetric g u D x y
  change D*A x y * |V x y| = D*A x y * |W x y|
  rw [hSym]
  by_cases hOcc : D*A y x=0
  · simp only [hOcc,zero_mul]
  · have hEq : (D*A y x)*V x y=(D*A y x)*W x y := by
      unfold V W
      rw [mul_sum,mul_sum]
      exact sum_congr rfl fun L hL=>
        effective_proxy_signed_induced_mask_exact u (L-2) hSort x y (F L) (hZero L hL)
    have hV := mul_left_cancel₀ hOcc hEq
    rw [hV]

#print axioms effective_proxy_signed_induced_all_lengths
end
end JSP960.TrueFourCycle

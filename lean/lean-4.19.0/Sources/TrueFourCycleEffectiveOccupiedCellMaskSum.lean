module

public import TrueFourCycleEffectiveOccupiedOfferInjection
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set JSP960.BookJointSurvival JSP960.BookPrivateCavity JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 900000 in
theorem effective_occupied_cells_eq_mask_sum (g : Graph) {h : ℝ} (hh : 0<h)
    (f : ∀ u : GraphVertex g, Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ) :
    (∑ b : EffectiveOccupiedLinkCells g, |f b.1 b.2.1.1 b.2.1.2|) =
      ∑ u : GraphVertex g,effectiveOccupiedAbs (fun x y=>h*effectivePhysicalLink g u h x y) (f u) := by
  let I (u : GraphVertex g) := effectivePhysicalSpoke g u
  let P (u : GraphVertex g) (b : I u×I u) :=
    offEndpoint u.1 b.1.1.1 ≠ offEndpoint u.1 b.2.1.1 ∧
      edge (offEndpoint u.1 b.1.1.1) (offEndpoint u.1 b.2.1.1)∈g.toFinset
  change (∑ b : Σ u : GraphVertex g,{b : I u×I u // P u b}, |f b.1 b.2.1.1 b.2.1.2|)=_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl ?_
  intro u _
  have hs := Finset.sum_subtype_eq_sum_filter (p:=P u)
      (s:=Finset.univ) (f:=fun b : I u×I u=>|f u b.1 b.2|)
  simp only [Finset.subtype_univ] at hs
  rw [hs,Finset.sum_filter]
  unfold effectiveOccupiedAbs
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro x _
  refine Finset.sum_congr rfl ?_
  intro y _
  unfold effectivePhysicalLink
  change (if P u (x,y) then |f u x y| else 0)=
    h*(if P u (x,y) then h⁻¹ else 0)*|f u x y|
  split_ifs
  · rw [mul_inv_cancel₀ hh.ne',one_mul]
  · rw [mul_zero,zero_mul]

#print axioms effective_occupied_cells_eq_mask_sum
end
end JSP960.TrueFourCycle


module

public import TrueFourCycleEffectiveSignedResourceProxyPathOccupiedAllErrors
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedCovariancePieces
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedShortSectorBound
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section

/-- A single induced common covariance sector is charged at a fixed
occupied endpoint, with the exact rectangular head split. This version
takes the *retained finite signed matrix* directly; the infinite
operator/tail approximation has already been paid before hLong. -/
theorem effective_proxy_signed_induced_finite_sector
    {I : Type*} {X : I→Type*} (M : Finset I)
    (all head : ∀ i,Finset (X i)) (hHead : ∀ i,head i⊆all i)
    (simple induced : ∀ i,X i→Prop)
    (f : ∀ i,X i→ℝ) (b : I→ℝ) (hb : ∀ i∈M,0≤b i)
    {L S R C : ℝ}
    (hLong : (∑ i∈M,b i*|∑ x∈all i\head i,f i x|)≤L)
    (hShort : (∑ i∈M,b i*(∑ x∈(head i).filter
      (fun x=>simple i x∧induced i x),|f i x|))≤S)
    (hRepeat : (∑ i∈M,b i*(∑ x∈(all i\head i).filter
      (fun x=>¬simple i x),|f i x|))≤R)
    (hChord : (∑ i∈M,b i*(∑ x∈(all i\head i).filter
      (fun x=>simple i x∧¬induced i x),|f i x|))≤C) :
    (∑ i∈M,b i*|∑ x∈(all i).filter (fun x=>simple i x∧induced i x),f i x|) ≤
    L+S+R+C := by
  classical
  let op (i : I) := ∑ x∈all i,f i x
  have hSigned : (∑ i∈M,b i*|op i-(∑ x∈head i,f i x)|)≤L := by
    have hEq (i : I) : op i-(∑ x∈head i,f i x)=∑ x∈all i\head i,f i x := by
      have H := sum_sdiff (hHead i) (f:=f i)
      unfold op
      linarith only [H]
    simpa only [hEq] using hLong
  have hNoTail : (∑ i∈M,b i*|(∑ x∈all i,f i x)-op i|)≤0 := by
    simp only [op,sub_self,abs_zero,mul_zero,sum_const_zero,le_refl]
  simpa only [add_zero] using effective_proxy_occupied_all_error_charges M all head hHead
    simple induced f op b hb hSigned hNoTail hShort hRepeat hChord

/-- Glue common signed pieces only after their physical endpoint
sums have been formed. Every subtracted independent piece is already
charged as a positive O(D⁻¹) correction. -/
theorem effective_proxy_signed_common_piece_sum {I : Type*} (S : Finset I)
    (w A B C D R : I→ℝ) (hw : ∀ i∈S,0≤w i)
    {a b c d r : ℝ}
    (hA : (∑ i∈S,w i*|A i|)≤a) (hB : (∑ i∈S,w i*|B i|)≤b)
    (hC : (∑ i∈S,w i*|C i|)≤c) (hD : (∑ i∈S,w i*|D i|)≤d)
    (hR : (∑ i∈S,w i*|R i|)≤r) :
    (∑ i∈S,w i*|(A i+B i+C i+D i)-R i|)≤a+b+c+d+r := by
  calc
    _ ≤ ∑ i∈S,w i*(|A i|+|B i|+|C i|+|D i|+|R i|) := by
      apply sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hw i hi)
      exact (abs_sub _ _).trans (add_le_add_right
        ((abs_add_le _ _).trans (add_le_add_right
          ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)) _)) _)
    _ ≤ _ := by
      simp only [mul_add,sum_add_distrib]
      exact add_le_add (add_le_add (add_le_add (add_le_add hA hB) hC) hD) hR

#print axioms effective_proxy_signed_induced_finite_sector
#print axioms effective_proxy_signed_common_piece_sum
end
end JSP960.TrueFourCycle

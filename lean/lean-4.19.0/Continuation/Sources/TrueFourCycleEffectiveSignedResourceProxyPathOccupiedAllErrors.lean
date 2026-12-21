module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedRosterPartition
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset
open scoped BigOperators Classical
noncomputable section

/-- Sum the physical signed operator comparison only after each
occupied incidence has grouped its whole word. Integrate or sum the
nonnegative correction bills independently: no short physical word
is required to be an unrestricted matrix word, nor vice versa. -/
theorem effective_proxy_occupied_all_error_charges
    {I : Type*} {X : I→Type*} (A : Finset I)
    (S short : ∀ i,Finset (X i)) (hSub : ∀ i,short i⊆S i)
    (simple induced : ∀ i,X i→Prop) (f : ∀ i,X i→ℝ)
    (op : I→ℝ) (w : I→ℝ) (hw : ∀ i∈A,0≤w i)
    {K₀ K₁ K₂ K₃ K₄ : ℝ}
    (hOp : (∑ i∈A,w i*|op i-(∑ x∈short i,f i x)|)≤K₀)
    (hTail : (∑ i∈A,w i*|(∑ x∈S i,f i x)-op i|)≤K₁)
    (hShort : (∑ i∈A,w i*(∑ x∈(short i).filter
      (fun x=>simple i x∧induced i x),|f i x|))≤K₂)
    (hRepeat : (∑ i∈A,w i*(∑ x∈(S i\short i).filter (fun x=>¬simple i x),
      |f i x|))≤K₃)
    (hChord : (∑ i∈A,w i*(∑ x∈(S i\short i).filter
      (fun x=>simple i x∧¬induced i x),|f i x|))≤K₄) :
    (∑ i∈A,w i*|∑ x∈(S i).filter (fun x=>simple i x∧induced i x),f i x|)≤
      K₀+K₁+K₂+K₃+K₄ := by
  classical
  let b₀ i := |op i-(∑ x∈short i,f i x)|
  let b₁ i := |(∑ x∈S i,f i x)-op i|
  let b₂ i := ∑ x∈(short i).filter (fun x=>simple i x∧induced i x),|f i x|
  let b₃ i := ∑ x∈(S i\short i).filter (fun x=>¬simple i x),|f i x|
  let b₄ i := ∑ x∈(S i\short i).filter (fun x=>simple i x∧¬induced i x),|f i x|
  calc
    _ ≤ ∑ i∈A,w i*(b₀ i+b₁ i+b₂ i+b₃ i+b₄ i) := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (effective_proxy_signed_roster_partition_abs (S i) (short i) (hSub i)
          (simple i) (induced i) (f i) (op i)) (hw i hi)
    _ = (∑ i∈A,w i*b₀ i)+(∑ i∈A,w i*b₁ i)+(∑ i∈A,w i*b₂ i)+
          (∑ i∈A,w i*b₃ i)+(∑ i∈A,w i*b₄ i) := by
      simp only [mul_add,sum_add_distrib]
    _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add hOp hTail) hShort) hRepeat) hChord

#print axioms effective_proxy_occupied_all_error_charges
end
end JSP960.TrueFourCycle

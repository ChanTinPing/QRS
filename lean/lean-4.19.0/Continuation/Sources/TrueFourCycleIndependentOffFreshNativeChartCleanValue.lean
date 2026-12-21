module

public import TrueFourCycleIndependentOffFreshNativeChartSigned
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem off_fresh_real_list_product_one (R : List ℝ) (h : ∀ r∈R,r=1) : R.prod=1 := by
  induction R with
  | nil => rfl
  | cons a R ih =>
    have ha : a=1 := h a (by simp)
    have hR : ∀ x∈R,x=1 := fun x hx=>h x (by simp [hx])
    simp [ha,ih hR]

/-- No sign or magnitude approximation remains after all the local
clean factors have been supplied. Their conversion from the global
canonical roster is deliberately kept upstream. -/
theorem off_fresh_signed_native_chart_value_of_clean
    (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (C : DegreeGateWordOffer→ℝ) (s : ℝ) (t : Offer) (l r : Edge)
    (ht : t∈degreeGateFirstOffers T e p)
    (hPair : degreeGateFirstChildren e t={l,r}) (hDistinct : l≠r)
    (m n : DegreeGateWordOffer) (hc0 : 0<C ([],t)) (hcS : C ([],t)≤s)
    (L R : List ℝ)
    (hL : OffFreshNativeArm T d l (some t)
      (C∘degreeGatePrependCandidate [(t,l)]) (C ([],t)) m L 1)
    (hR : OffFreshNativeArm T d r (some t)
      (C∘degreeGatePrependCandidate [(t,r)]) (C ([],t)) n R 1)
    {D : ℕ} {E : Edge} {P : Option Offer} {X : DegreeGateWordOffer→ℝ} {S : ℝ}
    {M N : DegreeGateWordOffer} (K : List ℝ)
    (hK : OffFreshNativeTrunk T D E P X S M N K
      (offFreshNativeMixedBit T (d+1) e p C s
        (degreeGatePrependCandidate [(t,l)] m)
        (degreeGatePrependCandidate [(t,r)] n)))
    (hKL : ∀ x∈K,x=1) (hLL : ∀ x∈L,x=1) (hRL : ∀ x∈R,x=1)
    (hA : ∀ q∈(degreeGateFirstOffers T e p).erase t,degreeGateCandidateFailure T d e C s q) :
    offFreshNativeMixedBit T D E P X S M N = (-1:ℝ)^(K.length+L.length+R.length+1) := by
  have hProd : (∏ q∈(degreeGateFirstOffers T e p).erase t,
      degreeGateTruth (degreeGateCandidateFailure T d e C s q))=1 := by
    apply Finset.prod_eq_one
    intro q hq
    simp [degreeGateTruth,hA q hq]
  rw [off_fresh_native_chart_signed T d e p C s t l r ht hPair hDistinct m n hc0 hcS
    L R 1 1 hL hR K hK]
  simp only [hProd,off_fresh_real_list_product_one _ hKL,off_fresh_real_list_product_one _ hLL,
    off_fresh_real_list_product_one _ hRL,mul_one]

#print axioms off_fresh_signed_native_chart_value_of_clean
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

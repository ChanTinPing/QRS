module

public import CriticalQueryReferenceVetoDependency
@[expose] public section

/-! Avoidance product approximation with a sum of pair costs per row,
rather than multiplying the largest pair cost by every neighbor. -/
namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {α ι : Type*} [Fintype α] [DecidableEq ι]

def vetoPairCost (P : FiniteLaw α) (A : ι→α→Prop) (i j : ι) : ℝ :=
  eventProb P (fun x=>A i x∧A j x)+eventProb P (A i)*eventProb P (A j)

omit [DecidableEq ι] in
theorem veto_pair_cost_nonneg (P : FiniteLaw α) (A : ι→α→Prop) (i j : ι) :
    0≤vetoPairCost P A i j :=
  add_nonneg (eventProb_nonneg _ _) (mul_nonneg (eventProb_nonneg _ _) (eventProb_nonneg _ _))

set_option maxHeartbeats 2600000 in
theorem veto_product_approx_weighted (P : FiniteLaw α) (A : ι→α→Prop)
    (Nbd : ι→Finset ι) (S : Finset ι) (c : ι→ℝ)
    (hc : ∀ i,0≤c i)
    (hRow : ∀ i∈S,∀ U⊆S,i∉U→∑ j∈U∩Nbd i,vetoPairCost P A i j≤c i)
    (hIndependent : ∀ i∈S,∀ U⊆S,i∉U→
      eventProb P (fun x => A i x∧avoids A (U\Nbd i) x) =
        eventProb P (A i)*eventProb P (avoids A (U\Nbd i))) :
    |eventProb P (avoids A S)-∏ i∈S,(1-eventProb P (A i))|≤∑ i∈S,c i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have H : eventProb P (avoids A ∅)=1 := by simp [eventProb,avoids,P.total]
    simp [H]
  | insert i S hi ih =>
    have hsub : S⊆insert i S := Finset.subset_insert _ _
    have hInd := hIndependent i (mem_insert_self ..) S hsub hi
    have hS : S\(S∩Nbd i)=S\Nbd i := by
      ext x
      simp only [mem_sdiff,mem_inter]
      tauto
    rw [←hS] at hInd
    have hStep := (veto_insert_approx P A S (S∩Nbd i) i hInd).trans
      (hRow i (mem_insert_self ..) S hsub hi)
    have hOld := ih (fun j hj U hU=>hRow j (hsub hj) U (hU.trans hsub))
      (fun j hj U hU=>hIndependent j (hsub hj) U (hU.trans hsub))
    let a := 1-eventProb P (A i)
    have ha₀ : 0≤a := sub_nonneg.mpr (eventProb_le_one P (A i))
    have ha₁ : a≤1 := by unfold a; linarith only [eventProb_nonneg P (A i)]
    rw [prod_insert hi,sum_insert hi]
    change |eventProb P (avoids A (insert i S))-a*(∏ j∈S,(1-eventProb P (A j)))|≤_
    rw [show eventProb P (avoids A (insert i S))-a*(∏ j∈S,(1-eventProb P (A j))) =
        (eventProb P (avoids A (insert i S))-a*eventProb P (avoids A S))+
        a*(eventProb P (avoids A S)-∏ j∈S,(1-eventProb P (A j))) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg ha₀]
    have hOld' := (mul_le_mul_of_nonneg_left hOld ha₀).trans
      (mul_le_of_le_one_left (sum_nonneg (fun j _=>hc j)) ha₁)
    exact add_le_add hStep hOld'

#print axioms veto_product_approx_weighted
end
end JSP960.CriticalQuery.Reference

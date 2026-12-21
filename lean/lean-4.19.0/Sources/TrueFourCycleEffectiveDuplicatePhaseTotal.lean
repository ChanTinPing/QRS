module

public import TrueFourCycleEffectiveDuplicatePhaseAggregate
public import TrueFourCycleEffectiveOverlapGeometric
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset MeasureTheory
open scoped BigOperators
noncomputable section

/-- The two simplices give two factorials. One physical rim roster
appears in both independent probes; the second traversal supplies the
small extra entry bound. Summing all nonempty overlaps is geometric
at the normalized (S T/h) scale. -/
theorem effective_duplicate_nonempty_aggregate_total
    {U V N x : ℝ} (hU : 0≤U) (hV : 0≤V) (hN : 0≤N)
    (hx : 0≤x) (hHalf : x≤1/2) (K : ℕ)
    (bill : ℕ→ℝ)
    (hBill : ∀ j∈range K,bill (j+1)≤(U*V)*N*(x^(j+1)/((j+1).factorial:ℝ)^2)) :
    ∑ j∈range K,bill (j+1) ≤ (U*V)*N*(2*x) := by
  calc
    _ ≤ ∑ j∈range K,(U*V)*N*(x^(j+1)/((j+1).factorial:ℝ)^2) := Finset.sum_le_sum hBill
    _ = (U*V)*N*(∑ j∈range K,x^(j+1)/((j+1).factorial:ℝ)^2) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (effective_overlap_geometric hx hHalf K) (by positivity)

theorem effective_duplicate_phase_aggregate_total {I : Type*} [Fintype I] [DecidableEq I]
    (A B : ℝ→Matrix I I ℝ) {p q : ℝ} (hp : 0≤p) (hq : 0≤q)
    (hA : ∀ t i j,|A t i j|≤q)
    (hB1 : ∀ t i,rowAbs (B t) i≤p) (hB2 : ∀ t j,columnAbs (B t) j≤p)
    {S T U V : ℝ} (hS : 0≤S) (hT : 0≤T) (hU : 0≤U) (hV : 0≤V)
    (hTiny : q*p*S*T≤1/2) (K : ℕ)
    (L R : (k : ℕ)→((Fin k→ℝ)×(Fin k→ℝ))→Matrix I I ℝ)
    (hL : ∀ k z i,columnAbs (L k z) i≤U) (hR : ∀ k z j,rowAbs (R k z) j≤V)
    (hI : ∀ k i j,Integrable (fun z=>(L k z*effectiveDuplicatePathProduct A B k z.1
      (fun i=>z.2 i.rev)*R k z) i j)
        ((effectiveOrderedPhaseMeasure k S).prod (effectiveOrderedPhaseMeasure k T))) :
    ∑ j∈range K,effectiveEntryAbsSum (effectiveEntryIntegral
      ((effectiveOrderedPhaseMeasure (j+1) S).prod (effectiveOrderedPhaseMeasure (j+1) T))
      (fun z=>L (j+1) z*effectiveDuplicatePathProduct A B (j+1) z.1
        (fun i=>z.2 i.rev)*R (j+1) z)) ≤
      (U*V)*(Fintype.card I : ℝ)*(2*(q*p*S*T)) := by
  let bill (k : ℕ) := effectiveEntryAbsSum (effectiveEntryIntegral
      ((effectiveOrderedPhaseMeasure k S).prod (effectiveOrderedPhaseMeasure k T))
      (fun z=>L k z*effectiveDuplicatePathProduct A B k z.1 (fun i=>z.2 i.rev)*R k z))
  change ∑ j∈range K,bill (j+1) ≤ _
  refine effective_duplicate_nonempty_aggregate_total (N:=(Fintype.card I : ℝ)) hU hV (by positivity) (by positivity)
    hTiny K bill ?_
  intro j _
  exact effective_duplicate_phase_ordered_aggregate A B hp hq hA hB1 hB2 (j+1)
    hS hT hU hV (L _) (R _) (hL _) (hR _) (hI _)

#print axioms effective_duplicate_phase_aggregate_total
end
end JSP960.TrueFourCycle

module

-- Unverified source: follow-on to the same-ordered physical-time replay.
public import TrueFourCycleNativeSourcePhysicalApex
@[expose] public section

/-! Reindex the pointwise actual weighted transfer over the three
distinguished edge positions. The accepted prefix does not choose a
new horizon/order. We bound each of the three deterministic swaps in
the same accepted-prefix law and add their costs. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section

def nativePhysicalRoleSwap (i : Fin 3) : Equiv.Perm (Fin 3) := Equiv.swap 0 i

theorem native_physical_role_swap_reads_actual_slot (T : Offer) (i : Fin 3) :
    nativeGateRootOrder T (nativePhysicalRoleSwap i) 0 = nativeOrderedTriangleRoot T i := by
  simp [nativeGateRootOrder,nativePhysicalRoleSwap]

theorem eventually_native_raw_sources_physical_all_roles :
    ∀ᶠ n : ℕ in atTop,
      let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
      let D := lowerCommonD n
      (∑ T∈physicalCompleteOffers n,∑ i : Fin 3,∑ h∈Q.outcomes,Q.weight h*
        (∫ t, Real.sqrt (1+2*D*t)*
          |nativeSourceOrderedEqualError n T (nativePhysicalRoleSwap i) t h| ∂clockMeasure)) ≤
          4419*(n:ℝ)^(3/4+sharedCutEta:ℝ)
      ∧
      (∑ T∈physicalCompleteOffers n,∑ i : Fin 3,∑ h∈Q.outcomes,Q.weight h*
        (∫ z,if z.2≤z.1 then effectiveLinkPhysicalProfile D z.1*
              |nativeSourceMixedError n T (nativePhysicalRoleSwap i) z.1 z.2 h| else 0
          ∂clockMeasure.prod clockMeasure)) ≤ 1473*(n:ℝ)^(3/4:ℝ) := by
  filter_upwards [eventually_native_raw_sources_physical_actual_rate] with n hRate
  intro Q D
  constructor
  · rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _ : Fin 3,(1473*(n:ℝ)^(3/4+sharedCutEta:ℝ)) :=
        Finset.sum_le_sum (fun i _ => (hRate (fun _ => nativePhysicalRoleSwap i)).1)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring
  · rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _ : Fin 3,(491*(n:ℝ)^(3/4:ℝ)) :=
        Finset.sum_le_sum (fun i _ => (hRate (fun _ => nativePhysicalRoleSwap i)).2)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring

#print axioms eventually_native_raw_sources_physical_all_roles
end
end JSP960.TrueFourCycle

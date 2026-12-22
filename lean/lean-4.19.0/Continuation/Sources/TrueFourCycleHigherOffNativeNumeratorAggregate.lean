module

public import TrueFourCycleHigherOffActualTypedBit
public import TrueFourCycleHigherOffPaidCellAggregate
public import TrueFourCycleHigherOffNativeCappedRate
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival JSP960.CodegreeMomentAssembly
open Filter Finset
open scoped BigOperators Topology Classical
noncomputable section

abbrev HigherOffTuple (n : ℕ) := Fin n × Fin n × Fin n × Fin n
abbrev HigherOffBin := Finset (Fin 4) × Finset (Fin 6)

def higherOffLiteralBinContribution (n : ℕ) (g : Graph)
    (cell : HigherOffTuple n→Finset (Fin 6)) (v : HigherOffTuple n) (bin : HigherOffBin) : ℝ :=
  let a := v.1
  let b := v.2.1
  let c := v.2.2.1
  let d := v.2.2.2
  let T := physicalCompleteOffers n
  if distinctCycle a b c d ∧ bin.1∈higherOrOppositeRims ∧ bin.2=cell v then
    suffixPartitionContribution (suffixLaw T g) (nativeRimOffReadout T g a b c d)
      (nativePrefixMeanDensity n g) bin.1
  else 0

/-- The native numerator is exactly a sum of physically labelled
rims and cells; no non-injective tuples and no extra factor of 8. -/
theorem higher_off_native_numerator_bin_exact (n : ℕ) (g : Graph)
    (cell : HigherOffTuple n→Finset (Fin 6)) :
    prefixHigherOffNumerator n g =
      ∑ v : HigherOffTuple n,∑ bin : HigherOffBin,higherOffLiteralBinContribution n g cell v bin := by
  unfold prefixHigherOffNumerator cycleFold
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  by_cases h : distinctCycle a b c d
  · unfold nativeRimHigherOff
    rw [ite_eq_left h]
    have hU : (Finset.univ.filter (fun S : Finset (Fin 4) => S∈higherOrOppositeRims)) =
        higherOrOppositeRims := by ext S; simp
    conv_lhs => rw [←hU,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S _
    by_cases hS : S∈higherOrOppositeRims
    · simp [higherOffLiteralBinContribution,h,hS,Finset.sum_ite_eq']
    · simp [higherOffLiteralBinContribution,h,hS]
  · simp [higherOffLiteralBinContribution,h]

theorem higher_off_native_guarded_numerator_of_paid_bins
    (n : ℕ) (hn : 1≤n)
    (keep : PrefixTrace (lowerCommonSteps n)→Bool)
    (cell : PrefixTrace (lowerCommonSteps n)→HigherOffTuple n→Finset (Fin 6))
    (hPaid : ∀ v bin,
      mean (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
        (fun w=>if keep w then |higherOffLiteralBinContribution n
          (host (physicalCompleteGraph n) w) (cell w) v bin| else 0) ≤
        2*(n:ℝ)^(-279/100:ℝ)) :
    mean (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>if keep w then |prefixHigherOffNumerator n (host (physicalCompleteGraph n) w)| else 0) ≤
      2048*(n:ℝ)^(121/100:ℝ) := by
  let D := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
  have hA := higher_off_accepted_abs_roster_aggregate D keep
    (fun w v bin=>higherOffLiteralBinContribution n (host (physicalCompleteGraph n) w) (cell w) v bin)
    (fun w=>prefixHigherOffNumerator n (host (physicalCompleteGraph n) w))
    (fun (_ : HigherOffTuple n) (_ : HigherOffBin)=>2*(n:ℝ)^(-279/100:ℝ))
    (fun w _ _=>higher_off_native_numerator_bin_exact n _ (cell w)) hPaid
  refine hA.trans_eq ?_
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_finset,Nat.cast_mul,Nat.cast_pow]
  rw [show (n:ℝ)*(n*(n*n))=(n:ℝ)^4 by ring,←Real.rpow_natCast (n:ℝ) 4]
  calc
    _ = (2048:ℝ)*((n:ℝ)^(4:ℝ)*(n:ℝ)^(-279/100:ℝ)) := by norm_num; ring
    _ = _ := by rw [←Real.rpow_add hn0]; norm_num

#print axioms higher_off_native_numerator_bin_exact
#print axioms higher_off_native_guarded_numerator_of_paid_bins
end
end JSP960.TrueFourCycle

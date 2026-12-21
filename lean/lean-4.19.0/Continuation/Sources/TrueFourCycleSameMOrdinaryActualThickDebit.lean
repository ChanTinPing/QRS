module

public import TrueFourCycleIndependentOffThickActualDebit
public import TrueFourCycleIndependentOffThickRestrictedGramGrid
public import TrueFourCycleSameMOrdinaryThickGuard
public import TrueFourCycleSameMOrdinaryDebitBandSharpTail
@[expose] public section

/-! Source only. This module connects the genuine thick signed debit
and its accepted affine grid to the historical stopped debit. -/
namespace JSP960.TrueFourCycle
open Real Finset Filter
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators Topology
noncomputable section

theorem ordinary_thick_good_iff_off_thick_physical_guard
    (n r i : ℕ) (a : ℝ) (G : Graph) :
    ordinaryThickGood n r a i G ↔ offThickPhysicalGuard n r a i G := by
  let z := ordinaryThickState i G
  constructor
  · intro hg
    have hi : i≤sharedBFLH n := hg.1.1.1.1.1
    have hz : physicalCompleteStateOK n z := hg.1.1.1.1.2.1
    have hDegree : ¬longInjectiveDegreeBad n z := fun h=>hg.2 (Or.inl h)
    have hStripe : longInjectiveStripe n z := not_not.mp (fun h=>hg.2 (Or.inr h))
    exact ⟨hg.1,(sharedBFLBeforeStrips_iff n canonicalBFLM longInjectiveGamma z).mpr
      ⟨hi,hz,hStripe⟩,hDegree⟩
  · intro hg
    have hStripe : longInjectiveStripe n z :=
      ((sharedBFLBeforeStrips_iff n canonicalBFLM longInjectiveGamma z).mp hg.2.1).2.2
    exact ⟨hg.1,fun h=>h.elim hg.2.2 (fun hn=>hn hStripe)⟩

theorem ordinary_thick_actual_price_nonnegative (n i : ℕ) (v : ℝ) :
    0≤offThickActualDebitPrice n i v := by
  have h : 0≤sharedBFLD n i := by unfold sharedBFLD; positivity
  unfold offThickActualDebitPrice
  exact div_nonneg (by positivity) (Real.rpow_nonneg h _)

theorem eventually_ordinary_thick_actual_sharp_step {a v : ℝ}
    (ha : 0<a) (ha' : a/4≤2*sharedCutEta) (hv : 0<v)
    (hv' : v≤canonicalBFLGamma/10000) (r : ℕ) (base : Offer) :
    ∀ᶠ n : ℕ in atTop,∀ i∈ordinaryThickBand n,
      ordinaryNativeSharpStepLower n r a base (ordinaryNominalCenter n) i
        (offThickActualDebitPrice n i v) := by
  filter_upwards [off_thick_actual_debit_price ha ha' hv hv' r] with n hStep
  intro i hi
  have hi' : i<actualCut (3/20:ℝ) n := (Finset.mem_Ico.mp hi).2
  refine ⟨ordinary_thick_actual_price_nonnegative n i v,?_⟩
  intro G hg
  have hDebit :
      ordinaryNativeNegativeDebit n base (ordinaryNominalCenter n) i G≤
        offThickActualDebitPrice n i v :=
    hStep i hi' G ((ordinary_thick_good_iff_off_thick_physical_guard n r i a G).mp hg) base
  rw [ordinary_native_negative_debit_eq] at hDebit
  have hNeg := (le_max_right (0:ℝ) _).trans hDebit
  simpa only [neg_neg] using neg_le_neg hNeg

theorem ordinary_thick_actual_price_sum (n : ℕ) (hn : 12≤n) (v : ℝ) :
    (∑ i∈ordinaryThickBand n,offThickActualDebitPrice n i v)≤
      4000*(n:ℝ)^(59/40+1/500+1000*v) := by
  have hSub : ordinaryThickBand n ⊆ range (actualCut (3/20:ℝ) n) :=
    fun _ hi=>mem_range.mpr (Finset.mem_Ico.mp hi).2
  calc
    _ ≤ ∑ i∈range (actualCut (3/20:ℝ) n),offThickActualDebitPrice n i v :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub (fun i _ _=>
        ordinary_thick_actual_price_nonnegative n i v)
    _ ≤ _ := by
      simpa only [offThickActualDebitPrice,←add_assoc,show (24000:ℝ)/6=4000 by norm_num] using
        off_thick_restricted_cubic_grid n hn 24000 (1/500+1000*v) (by norm_num)

theorem ordinary_actual_thick_sharp_band_budget {a v : ℝ}
    (ha : 0<a) (ha' : a/4≤2*sharedCutEta) (hv : 0<v)
    (hv' : v≤canonicalBFLGamma/10000) (r : ℕ) (base : Offer) :
    ordinaryActualSharpBandBudget r a base ordinaryThickBand
      (fun n i=>offThickActualDebitPrice n i v) := by
  have hvSmall : 1000*v≤1000*(canonicalBFLGamma/10000) :=
    mul_le_mul_of_nonneg_left hv' (by norm_num)
  have hGap : (59/40+1/500+1000*(canonicalBFLGamma/10000):ℝ)<3/2 := by
    norm_num [canonicalBFLGamma,canonicalBFLM]
  have hz : (59/40+1/500+1000*v:ℝ)<3/2 := by linarith only [hvSmall,hGap]
  apply ordinary_actual_sharp_band_budget_of_power r a base ordinaryThickBand _
    4000 (59/40+1/500+1000*v) hz (eventually_ordinary_thick_actual_sharp_step ha ha' hv hv' r base)
  filter_upwards [eventually_ge_atTop (12:ℕ)] with n hn
  exact ordinary_thick_actual_price_sum n hn v

/-- The stopped thick debit with the original guard pays the extra
probability of the failed sharp guard on the same original rank. -/
theorem eventually_ordinary_actual_thick_old_guard_paid {a v : ℝ}
    (ha : 0<a) (ha' : a/4≤2*sharedCutEta) (hv : 0<v)
    (hv' : v≤canonicalBFLGamma/10000) (r : ℕ) (base : Offer) :
    ∀ᶠ n : ℕ in atTop,
      ordinaryNativeDebitOn n r a base (ordinaryNominalCenter n) (ordinaryThickBand n)≤
        4000*(n:ℝ)^(59/40+1/500+1000*v)+7296*(n:ℝ)^(-6:ℝ) := by
  filter_upwards [eventually_ordinary_thick_actual_sharp_step ha ha' hv hv' r base,
    eventually_ordinary_native_old_step_crude ha ha',
    eventually_ordinary_actual_add_sharp_guard 10 (by norm_num),
    eventually_ge_atTop (12:ℕ)] with n hSharp hCrude hLost hn
  have hn₁ : 1≤n := by omega
  have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hJ := (ordinary_actual_quarter_join_order n hn₁).2
  let E := 7296*(n:ℝ)^(-8:ℝ)
  have hSum :
      ordinaryNativeDebitOn n r a base (ordinaryNominalCenter n) (ordinaryThickBand n)≤
        ∑ i∈ordinaryThickBand n,(offThickActualDebitPrice n i v+E) := by
    unfold ordinaryNativeDebitOn
    refine sum_le_sum fun i hi=>?_
    have hi' : i≤lowerCommonSteps n := (Finset.mem_Ico.mp hi).2.le.trans hJ
    exact ordinary_paid_sharp_error_pointwise n r i a base (ordinaryNominalCenter n) _
      hn₁ (hSharp i hi) (hCrude r i hi' base) (hLost i hi' r a)
  have hCardNat : (ordinaryThickBand n).card≤lowerCommonSteps n := by
    rw [ordinaryThickBand,Nat.card_Ico]
    exact (Nat.sub_le _ _).trans hJ
  have hCard : ((ordinaryThickBand n).card:ℝ)≤(n:ℝ)^2 :=
    (show ((ordinaryThickBand n).card:ℝ)≤(lowerCommonSteps n:ℝ) by exact_mod_cast hCardNat).trans
      (ordinary_finite_band_card_upper n hn)
  have hError : ((ordinaryThickBand n).card:ℝ)*E≤7296*(n:ℝ)^(-6:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hCard (by unfold E; positivity)).trans_eq ?_
    unfold E
    calc
      _ = 7296*((n:ℝ)^2*(n:ℝ)^(-8:ℝ)) := by ring
      _ = _ := by rw [←Real.rpow_natCast (n:ℝ) 2,←Real.rpow_add hN]; norm_num
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hSum
  exact hSum.trans (add_le_add (ordinary_thick_actual_price_sum n hn v) hError)

#print axioms ordinary_thick_good_iff_off_thick_physical_guard
#print axioms ordinary_actual_thick_sharp_band_budget
#print axioms eventually_ordinary_actual_thick_old_guard_paid
end
end JSP960.TrueFourCycle
module

public import TrueFourCycleSameMOrdinaryDebitBandSharp
@[expose] public section

/-! Pay the exact accepted-prefix sharp-guard shortfall while keeping
the historical stopped debit and the genuine .15 cut unchanged. -/
namespace JSP960.TrueFourCycle
open Finset Real Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators Topology
noncomputable section

def ordinaryActualSharpBandBudget (r : ℕ) (a : ℝ) (base : Offer) (I : ℕ→Finset ℕ)
    (B : ℕ→ℕ→ℝ) : Prop :=
  (∀ᶠ n : ℕ in atTop,∀ i∈I n,ordinaryNativeSharpStepLower n r a base (ordinaryNominalCenter n) i (B n i)) ∧
  Tendsto (fun n : ℕ=>(∑ i∈I n,B n i)/(n:ℝ)^(3/2:ℝ)) atTop (𝓝 0)

theorem ordinary_actual_sharp_band_budget_of_power (r : ℕ) (a : ℝ) (base : Offer)
    (I : ℕ→Finset ℕ) (B : ℕ→ℕ→ℝ) (C z : ℝ) (hz : z<(3/2:ℝ))
    (hStep : ∀ᶠ n : ℕ in atTop,∀ i∈I n,
      ordinaryNativeSharpStepLower n r a base (ordinaryNominalCenter n) i (B n i))
    (hPower : ∀ᶠ n : ℕ in atTop,(∑ i∈I n,B n i)≤C*(n:ℝ)^z) :
    ordinaryActualSharpBandBudget r a base I B := by
  refine ⟨hStep,ordinary_band_series_tendsto_power I B C z hz ?_ hPower⟩
  filter_upwards [hStep] with n hStep
  exact sum_nonneg (fun i hi=>(hStep i hi).1)

theorem ordinary_finite_band_card_upper (n : ℕ) (hn : 12≤n) :
    ((lowerCommonSteps n:ℕ):ℝ)≤(n:ℝ)^2 := by
  have hE := (integer_cut_log_and_edges (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hn).1
  change (n:ℝ)^(1/2:ℝ)≤(n.choose 2:ℝ)-3*(lowerCommonSteps n:ℝ) at hE
  rw [Nat.cast_choose_two] at hE
  have hN : 0≤(n:ℝ) := Nat.cast_nonneg _
  have hR : 0≤(n:ℝ)^(1/2:ℝ) := Real.rpow_nonneg hN _
  have hH : 0≤(lowerCommonSteps n:ℝ) := Nat.cast_nonneg _
  nlinarith only [hE,hN,hR,hH,sq_nonneg (n:ℝ)]

theorem ordinary_paid_sharp_error_pointwise (n r i : ℕ) (a : ℝ) (base : Offer) (q₀ B : ℝ)
    (hn : 1≤n) (hSharp : ordinaryNativeSharpStepLower n r a base q₀ i B)
    (hCrude : ordinaryNativeStepLower n r a base q₀ i (2432*(n:ℝ)^2))
    (hLost : prob (actualRankLaw (physicalCompleteOffers n)) (ordinarySharpLostOnRank n r a i)≤
      3*(n:ℝ)^(-10:ℝ)) :
    ordinaryNativeGuardedDebit n r a base q₀ i≤B+7296*(n:ℝ)^(-8:ℝ) := by
  have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  refine (ordinary_native_guarded_debit_le_sharp_plus_failure n r i a base q₀ B _ hSharp hCrude).trans ?_
  refine (add_le_add_right (mul_le_mul_of_nonneg_left hLost (by positivity)) B).trans_eq ?_
  have hEq : (2432*(n:ℝ)^2)*(3*(n:ℝ)^(-10:ℝ))=7296*(n:ℝ)^(-8:ℝ) := by
    calc
      _ = (7296:ℝ)*((n:ℝ)^2*(n:ℝ)^(-10:ℝ)) := by ring
      _ = _ := by rw [←Real.rpow_natCast (n:ℝ) 2,←Real.rpow_add hN]; norm_num
  rw [hEq]

set_option maxHeartbeats 900000 in
theorem ordinary_window_debit_paid_sharp_bands (n r : ℕ) (a : ℝ)
    (base : Offer) (q₀ : ℝ) (Bn Bm : ℕ→ℝ) (hn : 12≤n)
    (hThick : ∀ i∈ordinaryThickBand n,ordinaryNativeSharpStepLower n r a base q₀ i (Bn i))
    (hThin : ∀ i∈ordinaryThinBand n,ordinaryNativeSharpStepLower n r a base q₀ i (Bm i))
    (hCrude : ∀ i≤lowerCommonSteps n,ordinaryNativeStepLower n r a base q₀ i (2432*(n:ℝ)^2))
    (hLost : ∀ i≤lowerCommonSteps n,
      prob (actualRankLaw (physicalCompleteOffers n)) (ordinarySharpLostOnRank n r a i)≤
        3*(n:ℝ)^(-10:ℝ)) :
    ordinaryNativeWindowDebit n r (actualCut (1/4:ℝ) n) a base q₀≤
      ((∑ i∈ordinaryThickBand n,Bn i)+(∑ i∈ordinaryThinBand n,Bm i))+
        7296*(n:ℝ)^(-6:ℝ) := by
  have hn₁ : 1≤n := by omega
  have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  obtain ⟨hAJ,hJH⟩ := ordinary_actual_quarter_join_order n hn₁
  let E := 7296*(n:ℝ)^(-8:ℝ)
  have hE : 0≤E := by unfold E; positivity
  let A := ordinaryThickBand n
  let B := ordinaryThinBand n
  have hAL (i : ℕ) (hi : i∈A) : i≤lowerCommonSteps n :=
    (Finset.mem_Ico.mp hi).2.le.trans hJH
  have hBL (i : ℕ) (hi : i∈B) : i≤lowerCommonSteps n := (Finset.mem_Ico.mp hi).2.le
  have hLeft : ordinaryNativeDebitOn n r a base q₀ A≤∑ i∈A,(Bn i+E) := by
    unfold ordinaryNativeDebitOn
    exact sum_le_sum fun i hi=>ordinary_paid_sharp_error_pointwise n r i a base q₀ _ hn₁
      (hThick i hi) (hCrude i (hAL _ hi)) (hLost i (hAL _ hi))
  have hRight : ordinaryNativeDebitOn n r a base q₀ B≤∑ i∈B,(Bm i+E) := by
    unfold ordinaryNativeDebitOn
    exact sum_le_sum fun i hi=>ordinary_paid_sharp_error_pointwise n r i a base q₀ _ hn₁
      (hThin i hi) (hCrude i (hBL _ hi)) (hLost i (hBL _ hi))
  have hCard : ((A.card:ℕ):ℝ)+((B.card:ℕ):ℝ)≤(n:ℝ)^2 := by
    have hNat : A.card+B.card≤lowerCommonSteps n := by
      unfold A B ordinaryThickBand ordinaryThinBand
      simp only [Nat.card_Ico]
      omega
    have hReal : (A.card:ℝ)+(B.card:ℝ)≤(lowerCommonSteps n:ℝ) := by exact_mod_cast hNat
    exact hReal.trans (ordinary_finite_band_card_upper n hn)
  have hFix : ((A.card:ℝ)+(B.card:ℝ))*E ≤ 7296*(n:ℝ)^(-6:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hCard hE).trans_eq ?_
    unfold E
    calc
      _ = (7296:ℝ)*((n:ℝ)^2*(n:ℝ)^(-8:ℝ)) := by ring
      _ = _ := by rw [←Real.rpow_natCast (n:ℝ) 2,←Real.rpow_add hN]; norm_num
  rw [ordinary_native_window_debit_eq_Ico,
    ordinary_native_debit_on_split n r (actualCut (1/4:ℝ) n) (ordinaryQuarterJoin n)
      (lowerCommonSteps n) a base q₀ hAJ hJH]
  change ordinaryNativeDebitOn n r a base q₀ A+ordinaryNativeDebitOn n r a base q₀ B≤_
  refine (add_le_add hLeft hRight).trans ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  change _≤((∑ i∈A,Bn i)+(∑ i∈B,Bm i))+7296*(n:ℝ)^(-6:ℝ)
  linarith only [hFix]

theorem ordinary_post_quarter_debit_small_of_actual_sharp_bands (r : ℕ) (a : ℝ)
    (ha : 0<a) (ha' : a/4≤2*sharedCutEta) (base : Offer) (Bn Bm : ℕ→ℕ→ℝ)
    (hThick : ordinaryActualSharpBandBudget r a base ordinaryThickBand Bn)
    (hThin : ordinaryActualSharpBandBudget r a base ordinaryThinBand Bm) :
    ordinaryPostQuarterDebitSmall r a base := by
  obtain ⟨hThick,hL⟩ := hThick
  obtain ⟨hThin,hR⟩ := hThin
  have hCast := (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  have hSmall := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<6)).comp hCast).const_mul (7296:ℝ)
  have hLim := (hL.add hR).add hSmall
  simp only [mul_zero,add_zero] at hLim
  unfold ordinaryPostQuarterDebitSmall
  refine squeeze_zero' (Eventually.of_forall (fun n=>?_)) ?_ hLim
  · rw [ordinary_native_window_debit_eq_Ico]
    exact div_nonneg (ordinary_native_debit_on_nonnegative n r a base _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · filter_upwards [hThick,hThin,eventually_ordinary_native_old_step_crude ha ha',
      eventually_ordinary_actual_add_sharp_guard 10 (by norm_num),
      eventually_ge_atTop (12:ℕ)] with n hThick hThin hCrude hLost hn
    have hN : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
    have hD : 1≤(n:ℝ)^(3/2:ℝ) := Real.one_le_rpow hN (by norm_num)
    have H := ordinary_window_debit_paid_sharp_bands n r a base (ordinaryNominalCenter n)
      (Bn n) (Bm n) hn hThick hThin (fun i hi=>hCrude r i hi base) (fun i hi=>hLost i hi r a)
    apply (div_le_div_of_nonneg_right H (zero_le_one.trans hD)).trans
    simp only [add_div]
    exact add_le_add_right (div_le_self (by positivity) hD) _

#print axioms ordinary_actual_sharp_band_budget_of_power
#print axioms ordinary_window_debit_paid_sharp_bands
#print axioms ordinary_post_quarter_debit_small_of_actual_sharp_bands
end
end JSP960.TrueFourCycle

module

public import TrueFourCycleThinJointGuardLoss
public import TrueFourCycleThinOrdinaryDebitFold
public import TrueFourCycleSameMOrdinaryActualThickDebit
public import TrueFourCycleSameMOrdinarySameMFromDebit
@[expose] public section

/-! Use a sector budget only after it bounds the negative part of the
full, same-host signed debit. The thin budget may use annealed sector
costs on the stronger joint guard. The guard loss is paid separately
in the historical compensator. -/
namespace JSP960.TrueFourCycle

open Finset Real Filter JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators Topology
noncomputable section

def ordinaryJointThinChargeMean (r n i : ℕ) (charge : Graph → ℝ) : ℝ :=
  guardedHostMean (physicalCompleteOffers n) (offLongRootJointGuard r n)
    charge i 0 (physicalCompleteGraph n)

private theorem ordinary_thin_joint_error_pointwise (n r i : ℕ) (a : ℝ)
    (base : Offer) (charge : Graph → ℝ) (hCharge : ∀ G, 0 ≤ charge G)
    (hDebit : ∀ G, offLongRootJointGuard r n i G →
      ordinaryNativeNegativeDebit n base (ordinaryNominalCenter n) i G ≤ charge G)
    (hn : 0 < n)
    (hCrude : ordinaryNativeStepLower n r a base (ordinaryNominalCenter n) i (2432*(n:ℝ)^2))
    (hLoss : prob (actualRankLaw (physicalCompleteOffers n)) (fun z =>
      actualRankGate (physicalCompleteOffers n) i (physicalCompleteGraph n)
        (degreeGateStrongPrefix n r a) z &&
      !actualRankGate (physicalCompleteOffers n) i (physicalCompleteGraph n)
        (offLongRootJointGuard r n) z) ≤ 15*(n:ℝ)^(-10:ℝ)) :
    ordinaryNativeGuardedDebit n r a base (ordinaryNominalCenter n) i ≤
      ordinaryJointThinChargeMean r n i charge + 36480*(n:ℝ)^(-8:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hStep := ordinary_native_guarded_debit_le_joint_mean_plus_loss
    n r i a base (ordinaryNominalCenter n) (2432*(n:ℝ)^2)
    (offLongRootJointGuard r n) charge hCharge hDebit hCrude
  have hScale : (2432*(n:ℝ)^2)*(15*(n:ℝ)^(-10:ℝ)) = 36480*(n:ℝ)^(-8:ℝ) := by
    calc
      _ = (36480:ℝ)*((n:ℝ)^2*(n:ℝ)^(-10:ℝ)) := by ring
      _ = _ := by rw [←Real.rpow_natCast (n:ℝ) 2,←Real.rpow_add hn']; norm_num
  exact hStep.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hLoss (by positivity)) _).trans_eq
    (congrArg (ordinaryJointThinChargeMean r n i charge + ·) hScale))

theorem eventually_ordinary_thin_joint_guard_paid
    {a : ℝ} (ha : 0 < a) (ha' : a/4 ≤ 2*sharedCutEta)
    (r : ℕ) (base : Offer) (C : ℕ → ℕ → Graph → ℝ)
    (hPos : ∀ n i G, 0 ≤ C n i G)
    (hJoint : ∀ᶠ n : ℕ in atTop, ∀ i∈ordinaryThinBand n, ∀ G,
      offLongRootJointGuard r n i G →
      ordinaryNativeNegativeDebit n base (ordinaryNominalCenter n) i G ≤ C n i G) :
    ∀ᶠ n : ℕ in atTop,
      ordinaryNativeDebitOn n r a base (ordinaryNominalCenter n) (ordinaryThinBand n) ≤
        (∑ i∈ordinaryThinBand n,ordinaryJointThinChargeMean r n i (C n i)) +
          36480*(n:ℝ)^(-6:ℝ) := by
  filter_upwards [hJoint,eventually_ordinary_native_old_step_crude ha ha',
    off_thin_joint_guard_rank_loss 10 (by norm_num),eventually_ge_atTop (12:ℕ)] with n hBud hCrude hLoss hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let E := 36480*(n:ℝ)^(-8:ℝ)
  have hE : 0≤E := by unfold E; positivity
  have hSum : ordinaryNativeDebitOn n r a base (ordinaryNominalCenter n) (ordinaryThinBand n) ≤
      ∑ i∈ordinaryThinBand n,(ordinaryJointThinChargeMean r n i (C n i)+E) := by
    unfold ordinaryNativeDebitOn
    refine sum_le_sum (fun i hi => ?_)
    have hi' : i ≤ lowerCommonSteps n := (mem_Ico.mp hi).2.le
    exact ordinary_thin_joint_error_pointwise n r i a base (C n i) (hPos n i)
      (hBud i hi) (by omega) (hCrude r i hi' base) (hLoss i hi' r a)
  have hCardNat : (ordinaryThinBand n).card ≤ lowerCommonSteps n := by
    rw [ordinaryThinBand,Nat.card_Ico]
    exact Nat.sub_le _ _
  have hCard : ((ordinaryThinBand n).card:ℝ)≤(n:ℝ)^2 :=
    (show ((ordinaryThinBand n).card:ℝ)≤(lowerCommonSteps n:ℝ) by exact_mod_cast hCardNat).trans
      (ordinary_finite_band_card_upper n hn)
  have hError : ((ordinaryThinBand n).card:ℝ)*E≤36480*(n:ℝ)^(-6:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hCard hE).trans_eq ?_
    unfold E
    calc
      _ = 36480*((n:ℝ)^2*(n:ℝ)^(-8:ℝ)) := by ring
      _ = _ := by rw [←Real.rpow_natCast (n:ℝ) 2,←Real.rpow_add hn']; norm_num
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hSum
  exact hSum.trans (add_le_add_right hError _)


/-- This is a thin-band condition on the stopped mean of the negative
part, allowing the standard annealed costs of exceptional sectors. -/
def OrdinaryJointThinBudget (r : ℕ) (base : Offer) (C : ℕ → ℕ → Graph → ℝ) : Prop :=
  (∀ n i G, 0 ≤ C n i G) ∧
  (∀ᶠ n : ℕ in atTop, ∀ i∈ordinaryThinBand n, ∀ G,
    offLongRootJointGuard r n i G →
      ordinaryNativeNegativeDebit n base (ordinaryNominalCenter n) i G ≤ C n i G) ∧
  Tendsto (fun n : ℕ =>
    (∑ i∈ordinaryThinBand n,ordinaryJointThinChargeMean r n i (C n i)) /
      (n:ℝ)^(3/2:ℝ)) atTop (𝓝 0)

theorem ordinary_post_quarter_debit_small_of_joint_thin
    (r : ℕ) (base : Offer) (C : ℕ → ℕ → Graph → ℝ) (hThin : OrdinaryJointThinBudget r base C) :
    ordinaryPostQuarterDebitSmall r nativeC4CutA base := by
  let v : ℝ := canonicalBFLGamma/10000
  let e : ℝ := 59/40+1/500+1000*v
  have hv : 0<v := by norm_num [v,canonicalBFLGamma,canonicalBFLM]
  have ha' : nativeC4CutA/4≤2*sharedCutEta := by
    have h := native_c4_cut_a_thin
    linarith only [h,native_c4_cut_a_pos]
  have he : e < (3/2:ℝ) := by norm_num [e,v,canonicalBFLGamma,canonicalBFLM]
  obtain ⟨hPos,hBudget,hThinLimit⟩ := hThin
  have hThickPaid := eventually_ordinary_actual_thick_old_guard_paid
    native_c4_cut_a_pos ha' hv le_rfl r base
  have hThinPaid := eventually_ordinary_thin_joint_guard_paid
    native_c4_cut_a_pos ha' r base C hPos hBudget
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hThickLimit : Tendsto (fun n : ℕ=>4000*(n:ℝ)^e/(n:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr he)).comp hCast).const_mul (4000:ℝ)
    simp only [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    change (4000:ℝ)*(n:ℝ)^(-(3/2-e))=4000*(n:ℝ)^e/(n:ℝ)^(3/2:ℝ)
    rw [mul_div_assoc,←Real.rpow_sub hN]
    congr 1
    ring
  have hErrorLimit := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<6)).comp hCast).const_mul (43776:ℝ)
  have hLim := (hThickLimit.add hThinLimit).add hErrorLimit
  simp only [mul_zero,add_zero] at hLim
  unfold ordinaryPostQuarterDebitSmall
  refine squeeze_zero' (Eventually.of_forall (fun n => ?_)) ?_ hLim
  · rw [ordinary_native_window_debit_eq_Ico]
    exact div_nonneg (ordinary_native_debit_on_nonnegative n r _ base _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · filter_upwards [hThickPaid,hThinPaid,eventually_ge_atTop (12:ℕ)] with n hA hB hn
    have hOne : 1≤n := by omega
    have hN₁ : 1≤(n:ℝ) := by exact_mod_cast hOne
    have hD : 1≤(n:ℝ)^(3/2:ℝ) := Real.one_le_rpow hN₁ (by norm_num)
    obtain ⟨hAJ,hJH⟩ := ordinary_actual_quarter_join_order n hOne
    rw [ordinary_native_window_debit_eq_Ico,
      ordinary_native_debit_on_split n r (actualCut (1/4:ℝ) n) (ordinaryQuarterJoin n)
        (lowerCommonSteps n) nativeC4CutA base (ordinaryNominalCenter n) hAJ hJH]
    have hSum :
        ordinaryNativeDebitOn n r nativeC4CutA base (ordinaryNominalCenter n) (ordinaryThickBand n) +
        ordinaryNativeDebitOn n r nativeC4CutA base (ordinaryNominalCenter n) (ordinaryThinBand n) ≤
          (4000*(n:ℝ)^e+(∑ i∈ordinaryThinBand n,ordinaryJointThinChargeMean r n i (C n i))) +
            43776*(n:ℝ)^(-6:ℝ) := by
      change ordinaryNativeDebitOn n r nativeC4CutA base (ordinaryNominalCenter n)
        (ordinaryThickBand n)≤4000*(n:ℝ)^e+7296*(n:ℝ)^(-6:ℝ) at hA
      linarith only [hA,hB]
    change (_ + _) / (n:ℝ)^(3/2:ℝ) ≤ _
    refine (div_le_div_of_nonneg_right hSum (zero_le_one.trans hD)).trans ?_
    simp only [add_div]
    exact add_le_add_right (div_le_self (by positivity) hD) _

theorem actual_static_sameM_TV_one_of_joint_thin
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop) (base : Offer)
    (C : ℕ → ℕ → ℕ → Graph → ℝ)
    (hThin : ∀ r : ℕ, OrdinaryJointThinBudget r base (C r)) :
    Tendsto (fun i=>nativeSameMTV (W i)) atTop (𝓝 1) :=
  actual_static_sameM_TV_one_of_post_quarter_signed_debit hInf base
    (fun r=>ordinary_post_quarter_debit_small_of_joint_thin r base (C r) (hThin r))

#print axioms eventually_ordinary_thin_joint_guard_paid
#print axioms ordinary_post_quarter_debit_small_of_joint_thin
#print axioms actual_static_sameM_TV_one_of_joint_thin

end
end JSP960.TrueFourCycle

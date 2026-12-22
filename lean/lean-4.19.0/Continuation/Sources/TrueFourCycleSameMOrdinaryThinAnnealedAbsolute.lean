module

public import TrueFourCycleSameMOrdinaryNominalAbsolute
@[expose] public section

/-! Source only. Transport the annealed, hostwise absolute thin drift
from the joint sharp prefix to the original stopping guard. -/
namespace JSP960.TrueFourCycle
open Finset Real Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.GlobalRankLaw JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity.SameM (t4_guarded_mean_eq_prefix_value)
open scoped Classical BigOperators Topology
noncomputable section

def ordinarySharpLossOn (n r i : ℕ) (a : ℝ) (S : ℕ→Graph→Prop)
    (z : ActualRank (physicalCompleteOffers n)) : Bool :=
  actualRankGate (physicalCompleteOffers n) i (physicalCompleteGraph n)
    (degreeGateStrongPrefix n r a) z &&
  !actualRankGate (physicalCompleteOffers n) i (physicalCompleteGraph n) S z

theorem ordinary_guarded_annealed_sharp_comparison (n r i : ℕ) (a : ℝ)
    (S : ℕ→Graph→Prop) (f : Graph→ℝ) (C : ℝ) (hf : ∀ G,0≤f G)
    (hCrude : ∀ G,degreeGateStrongPrefix n r a i G → f G≤C) :
    guardedHostMean (physicalCompleteOffers n) (degreeGateStrongPrefix n r a) f i 0
      (physicalCompleteGraph n) ≤
    guardedHostMean (physicalCompleteOffers n) S f i 0
      (physicalCompleteGraph n)+C*
      prob (actualRankLaw (physicalCompleteOffers n)) (ordinarySharpLossOn n r i a S) := by
  classical
  let T := physicalCompleteOffers n
  let G := physicalCompleteGraph n
  let O := degreeGateStrongPrefix n r a
  let Q := prefixLaw T i G
  let loss (w : PrefixTrace i) := decide (traceGood O 0 G w) && !decide (traceGood S 0 G w)
  have hRank : prob (actualRankLaw T) (ordinarySharpLossOn n r i a S)=prob Q loss :=
    rank_accepted_prefix_probability T i G (completeInitial_nodup n) loss
  rw [hRank]
  simp only [t4_guarded_mean_eq_prefix_value,prefixValue_eq_mixed_expectation]
  change mean Q (fun w=>if traceGood O 0 G w then f (host G w) else 0)≤
    mean Q (fun w=>if traceGood S 0 G w then f (host G w) else 0)+C*prob Q loss
  have hPoint (w : PrefixTrace i) :
      (if traceGood O 0 G w then f (host G w) else 0)≤
        (if traceGood S 0 G w then f (host G w) else 0)+C*bit (loss w) := by
    by_cases hO : traceGood O 0 G w <;> by_cases hS : traceGood S 0 G w
    · simp [hO,hS,loss,bit]
    · have hAt : O i (host G w) := by
        simpa only [Nat.zero_add] using native_c4_trace_endpoint O w hO
      simpa [hO,hS,loss,bit] using hCrude (host G w) hAt
    · simpa [hO,hS,loss,bit] using hf (host G w)
    · simp [hO,hS,loss,bit]
  unfold mean prob
  refine (Finset.sum_le_sum (fun w hw=>mul_le_mul_of_nonneg_left (hPoint w)
    (Q.weight_nonneg w hw))).trans_eq ?_
  simp only [mul_add,Finset.sum_add_distrib]
  congr 1
  simp_rw [mul_left_comm _ C]
  rw [←Finset.mul_sum]

def ordinaryNativeThinGuardAbsolute (n : ℕ) (base : Offer) (S : ℕ→Graph→Prop) : ℝ :=
  ∑ i∈ordinaryThinBand n,
    guardedHostMean (physicalCompleteOffers n) S
      (fun G=>|ordinaryNativeSignedLinearDrift n base (ordinaryNominalCenter n) i G|)
      i 0 (physicalCompleteGraph n)

def ordinaryNativeThinSharpAbsolute (n r : ℕ) (a : ℝ) (base : Offer) : ℝ :=
  ordinaryNativeThinGuardAbsolute n base (ordinaryThickGood n r a)

theorem eventually_ordinary_thin_absolute_compensator_le_guard {a : ℝ}
    (ha : 0<a) (ha' : a/4≤2*sharedCutEta) (r : ℕ) (base : Offer)
    (S : ℕ→ℕ→Graph→Prop) (K : ℝ) (hK : 0≤K)
    (hLoss : ∀ᶠ n : ℕ in atTop,∀ i≤lowerCommonSteps n,
      prob (actualRankLaw (physicalCompleteOffers n)) (ordinarySharpLossOn n r i a (S n))≤
        K*(n:ℝ)^(-10:ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      ordinaryNativeAbsoluteWindowCompensator n r (ordinaryQuarterJoin n) (lowerCommonSteps n)
        a base (ordinaryNominalCenter n)≤
      ordinaryNativeThinGuardAbsolute n base (S n)+(2432*K)*(n:ℝ)^(-6:ℝ) := by
  filter_upwards [eventually_ordinary_native_old_absolute_step_crude ha ha',hLoss,
    eventually_ge_atTop (12:ℕ)] with n hCrude hLost hn
  have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let E := (2432*K)*(n:ℝ)^(-8:ℝ)
  have hCorrection : (2432*(n:ℝ)^2)*(K*(n:ℝ)^(-10:ℝ))=E := by
    calc
      _ = (2432*K)*((n:ℝ)^2*(n:ℝ)^(-10:ℝ)) := by ring
      _ = E := by unfold E; rw [←Real.rpow_natCast (n:ℝ) 2,←Real.rpow_add hN]; norm_num
  let J := ordinaryThinBand n
  let f (i : ℕ) (G : Graph) :=
    |ordinaryNativeSignedLinearDrift n base (ordinaryNominalCenter n) i G|
  let B (i : ℕ) := guardedHostMean (physicalCompleteOffers n) (S n)
    (f i) i 0 (physicalCompleteGraph n)
  have hCap (i : ℕ) (hi : i∈J) :
      ordinaryNativeGuardedAbsoluteDrift n r a base (ordinaryNominalCenter n) i≤B i+E := by
    have hiH : i≤lowerCommonSteps n := (Finset.mem_Ico.mp hi).2.le
    have H := ordinary_guarded_annealed_sharp_comparison n r i a (S n) (f i) (2432*(n:ℝ)^2)
      (fun G=>abs_nonneg _) (hCrude r i hiH base)
    refine H.trans (add_le_add_right ?_ (B i))
    exact (mul_le_mul_of_nonneg_left (hLost i hiH) (by positivity)).trans_eq hCorrection
  have hCard : (J.card:ℝ)≤(n:ℝ)^2 := by
    apply le_trans _ (ordinary_finite_band_card_upper n hn)
    exact_mod_cast (show J.card≤lowerCommonSteps n by unfold J ordinaryThinBand; rw [Nat.card_Ico]; omega)
  have hE : (J.card:ℝ)*E≤(2432*K)*(n:ℝ)^(-6:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hCard (by unfold E; positivity)).trans_eq ?_
    unfold E
    calc
      _ = (2432*K)*((n:ℝ)^2*(n:ℝ)^(-8:ℝ)) := by ring
      _ = _ := by rw [←Real.rpow_natCast (n:ℝ) 2,←Real.rpow_add hN]; norm_num
  change (∑ i∈J,ordinaryNativeGuardedAbsoluteDrift n r a base (ordinaryNominalCenter n) i)≤
    (∑ i∈J,B i)+(2432*K)*(n:ℝ)^(-6:ℝ)
  refine (Finset.sum_le_sum fun i hi=>hCap i hi).trans ?_
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  exact add_le_add_right hE _

theorem ordinary_actual_nominal_private_absolute_guarded_tail_of_thin_guard
    {a v : ℝ} (ha : 0<a) (ha' : a/4≤2*sharedCutEta)
    (hv : 0<v) (hv' : v≤canonicalBFLGamma/10000) (r : ℕ) (base : Offer)
    (S : ℕ→ℕ→Graph→Prop) (K : ℝ) (hK : 0≤K)
    (hLoss : ∀ᶠ n : ℕ in atTop,∀ i≤lowerCommonSteps n,
      prob (actualRankLaw (physicalCompleteOffers n)) (ordinarySharpLossOn n r i a (S n))≤
        K*(n:ℝ)^(-10:ℝ))
    (hThin : Tendsto (fun n : ℕ=>ordinaryNativeThinGuardAbsolute n base (S n)/
      (n:ℝ)^(3/2:ℝ)) atTop (𝓝 0)) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n))
      (ordinaryNativePrefixPrivateAbsoluteBad n r (lowerCommonSteps n) a base
        (ordinaryNominalCenter n) (ε*(n:ℝ)^(3/2:ℝ)))) atTop (𝓝 0) := by
  apply ordinary_actual_nominal_private_absolute_guarded_tail_of_thin_compensator
    ha ha' hv hv' r base _ ε hε
  have hCast := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  have hError := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<6)).comp hCast).const_mul (2432*K)
  have hSum := hThin.add hError
  simp only [mul_zero,add_zero] at hSum
  refine squeeze_zero' (Eventually.of_forall (fun n=>?_)) ?_ hSum
  · apply div_nonneg _ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    exact Finset.sum_nonneg (fun i _=>ordinary_native_guarded_absolute_drift_nonnegative n r a base _ i)
  · filter_upwards [eventually_ordinary_thin_absolute_compensator_le_guard ha ha' r base S K hK hLoss,
      eventually_ge_atTop (1:ℕ)] with n hn hN
    have hD : 1≤(n:ℝ)^(3/2:ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
    refine (div_le_div_of_nonneg_right hn (zero_le_one.trans hD)).trans ?_
    rw [add_div]
    exact add_le_add_right (div_le_self (by positivity) hD) _

theorem ordinary_actual_nominal_private_absolute_guarded_tail_of_thin_sharp
    {a v : ℝ} (ha : 0<a) (ha' : a/4≤2*sharedCutEta)
    (hv : 0<v) (hv' : v≤canonicalBFLGamma/10000) (r : ℕ) (base : Offer)
    (hThin : Tendsto (fun n : ℕ=>ordinaryNativeThinSharpAbsolute n r a base/
      (n:ℝ)^(3/2:ℝ)) atTop (𝓝 0)) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n))
      (ordinaryNativePrefixPrivateAbsoluteBad n r (lowerCommonSteps n) a base
        (ordinaryNominalCenter n) (ε*(n:ℝ)^(3/2:ℝ)))) atTop (𝓝 0) := by
  apply ordinary_actual_nominal_private_absolute_guarded_tail_of_thin_guard
    ha ha' hv hv' r base (fun n=>ordinaryThickGood n r a) 3 (by norm_num) _ hThin ε hε
  filter_upwards [eventually_ordinary_actual_add_sharp_guard 10 (by norm_num)] with n hn
  exact fun i hi=>hn i hi r a

#print axioms ordinary_actual_nominal_private_absolute_guarded_tail_of_thin_guard
#print axioms ordinary_actual_nominal_private_absolute_guarded_tail_of_thin_sharp
end
end JSP960.TrueFourCycle

module

public import TrueFourCycleIndependentOffThickActualAbsolute
public import TrueFourCycleSameMOrdinaryActualThickDebit
public import TrueFourCycleSameMOrdinaryThickRawLedger
@[expose] public section

/-! Source-only exact old-guard compensator with the absolute value
outside the signed physical live-offer mean at each host. -/
namespace JSP960.TrueFourCycle
open Finset Real Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.GlobalRankLaw JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity.SameM (t4_guarded_mean_eq_prefix_value)
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 700000 in
/-- Pay only the old-but-not-sharp event on the actual rank. The
predicate loss is multiplied by one deterministic crude debit cap. -/
theorem ordinary_guarded_host_le_sharp_plus_failure
    (n r i : ℕ) (a : ℝ) (f : Graph→ℝ) (B C : ℝ)
    (hB : 0≤B)
    (hSharp : ∀ G,ordinaryThickGood n r a i G → f G≤B)
    (hCrude : ∀ G,degreeGateStrongPrefix n r a i G → f G≤C) :
    guardedHostMean (physicalCompleteOffers n) (degreeGateStrongPrefix n r a) f i 0
      (physicalCompleteGraph n)≤B+C*
        prob (actualRankLaw (physicalCompleteOffers n)) (ordinarySharpLostOnRank n r a i) := by
  classical
  let T := physicalCompleteOffers n
  let G := physicalCompleteGraph n
  let O := degreeGateStrongPrefix n r a
  let S := ordinaryThickGood n r a
  let Q := prefixLaw T i G
  let loss (w : PrefixTrace i) := decide (traceGood O 0 G w) && !decide (traceGood S 0 G w)
  have hRank : prob (actualRankLaw T) (ordinarySharpLostOnRank n r a i)=prob Q loss :=
    rank_accepted_prefix_probability T i G (completeInitial_nodup n) loss
  change guardedHostMean T O f i 0 G≤
    B+C*prob (actualRankLaw T) (ordinarySharpLostOnRank n r a i)
  rw [hRank,t4_guarded_mean_eq_prefix_value,prefixValue_eq_mixed_expectation]
  change mean Q (fun w=>if traceGood O 0 G w then f (host G w) else 0)≤_
  have hPoint (w : PrefixTrace i) :
      (if traceGood O 0 G w then f (host G w) else 0)≤
        B+C*bit (loss w) := by
    by_cases hO : traceGood O 0 G w
    · rw [ite_eq_left hO]
      by_cases hS : traceGood S 0 G w
      · have hAt : S i (host G w) := by
          simpa only [Nat.zero_add] using native_c4_trace_endpoint S w hS
        have hD := hSharp (host G w) hAt
        have hZ : loss w=false := by simp [loss,hO,hS]
        rw [hZ]
        change _≤B+C*0
        rw [mul_zero,add_zero]
        exact hD
      · have hAt : O i (host G w) := by
          simpa only [Nat.zero_add] using native_c4_trace_endpoint O w hO
        have hD := hCrude (host G w) hAt
        have hZ : loss w=true := by simp [loss,hO,hS]
        rw [hZ]
        change _≤B+C*1
        rw [mul_one]
        exact hD.trans (le_add_of_nonneg_left hB)
    · rw [ite_eq_right hO]
      have hZ : loss w=false := by simp [loss,hO]
      simpa [hZ,bit] using hB
  unfold mean prob
  refine (Finset.sum_le_sum (fun w hw=>mul_le_mul_of_nonneg_left (hPoint w)
    (Q.weight_nonneg w hw))).trans_eq ?_
  simp only [mul_add,Finset.sum_add_distrib]
  rw [←Finset.sum_mul,Q.total,one_mul]
  congr 1
  simp_rw [mul_left_comm _ C]
  rw [←Finset.mul_sum]

set_option maxHeartbeats 800000 in
/-- On the old gate there is already a coarse polynomial charge from
the known one-step score/tail ingredients; this bound never spends
the new sharp guard on an old-only outcome. -/
theorem eventually_ordinary_native_old_absolute_step_crude {a : ℝ} (ha : 0<a)
    (ha' : a/4≤2*sharedCutEta) :
    ∀ᶠ n : ℕ in atTop,∀ r i : ℕ,i≤lowerCommonSteps n → ∀ base : Offer,
      ∀ G,degreeGateStrongPrefix n r a i G →
        |ordinaryNativeSignedLinearDrift n base (ordinaryNominalCenter n) i G|≤2432*(n:ℝ)^2 := by
  let v : ℝ := canonicalBFLGamma/10000
  have hv : 0<v := by norm_num [v,canonicalBFLGamma,canonicalBFLM]
  have hv' : v≤canonicalBFLGamma/10000 := le_rfl
  filter_upwards [eventually_ordinary_actual_jump_and_taylor ha ha' hv hv',
    native_moving_stripe_jet_feasible v hv hv',eventually_ge_atTop (1:ℕ)] with n hJump hScale hn
  intro r i hi base
  let N := (n:ℝ)
  let h := sharedBFLD n i
  let P := N^(16*v)
  let C := 2432*N^2
  have hN₁ : 1≤N := by unfold N; exact_mod_cast hn
  have hN : 0<N := zero_lt_one.trans_le hN₁
  have hH : 1≤h := (hScale i hi).1
  have hS : 1≤√h := Real.one_le_sqrt.mpr hH
  have hN₂ : N≤N^2 := by nlinarith only [mul_nonneg hN.le (sub_nonneg.mpr hN₁)]
  have hRoot : √N≤N := (Real.sqrt_le_sqrt hN₂).trans_eq (Real.sqrt_sq hN.le)
  have hP : P^4≤N := by
    unfold P
    rw [←Real.rpow_mul_natCast hN.le]
    exact (Real.rpow_le_rpow_of_exponent_le hN₁
      (by norm_num [v,canonicalBFLGamma,canonicalBFLM] : 16*v*(4:ℕ)≤(1:ℝ))).trans_eq
        (Real.rpow_one N)
  have hC : 0≤C := by unfold C; positivity
  intro G hGood
  obtain ⟨hq,hqCap⟩ := ordinary_nominal_center_window_caps hn
  let T := liveProposals (physicalCompleteOffers n) G
  let F (t : Offer) := ordinaryPrivateLinearJump n base (ordinaryNominalCenter n) G t
  have hEntry (t : Offer) (ht : t∈T) : |F t|≤C := by
    obtain ⟨hErr,hDiff⟩ := hJump r i G hGood base (ordinaryNominalCenter n) hq hqCap t ht
    have hE : |ordinaryPrivateC4 n base (ordinaryNominalCenter n) (removeOffer G t)-
        ordinaryPrivateC4 n base (ordinaryNominalCenter n) G-F t|≤384*P^4/h := hErr
    have hD : |ordinaryPrivateC4 n base (ordinaryNominalCenter n) (removeOffer G t)-
        ordinaryPrivateC4 n base (ordinaryNominalCenter n) G|≤2048*P^4*√N/√h := hDiff
    have hEC : 384*P^4/h≤384*N := by
      apply (div_le_iff₀ (zero_lt_one.trans_le hH)).mpr
      calc
        _≤384*N := mul_le_mul_of_nonneg_left hP (by norm_num)
        _≤384*N*h := le_mul_of_one_le_right (by positivity) hH
    have hDC : 2048*P^4*√N/√h≤2048*N^2 := by
      apply (div_le_iff₀ (zero_lt_one.trans_le hS)).mpr
      calc
        _≤2048*N*N := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hP (by norm_num)) hRoot
            (Real.sqrt_nonneg _) (by positivity)
        _=2048*N^2 := by ring
        _≤2048*N^2*√h := le_mul_of_one_le_right (by positivity) hS
    have hE' := abs_le.mp (hE.trans hEC)
    have hD' := abs_le.mp (hD.trans hDC)
    unfold C
    apply abs_le.mpr
    constructor <;>
      linarith only [hE'.1,hE'.2,hD'.1,hD'.2,
        mul_le_mul_of_nonneg_left hN₂ (by norm_num : (0:ℝ)≤384)]
  change |(∑ t∈T,F t)/(T.card:ℝ)|≤C
  by_cases hT : T.Nonempty
  · exact ordinary_thick_box_mean_abs T hT F C hEntry
  · simp [Finset.not_nonempty_iff_eq_empty.mp hT,hC]

def ordinaryNativeGuardedAbsoluteDrift
    (n r : ℕ) (a : ℝ) (base : Offer) (q₀ : ℝ) (i : ℕ) : ℝ :=
  guardedHostMean (physicalCompleteOffers n) (degreeGateStrongPrefix n r a)
    (fun G=>|ordinaryNativeSignedLinearDrift n base q₀ i G|) i 0 (physicalCompleteGraph n)

theorem ordinary_native_guarded_absolute_drift_nonnegative (n r : ℕ) (a : ℝ) (base : Offer)
    (q₀ : ℝ) (i : ℕ) : 0≤ordinaryNativeGuardedAbsoluteDrift n r a base q₀ i := by
  unfold ordinaryNativeGuardedAbsoluteDrift
  have h := guardedHostMean_mono (physicalCompleteOffers n) (degreeGateStrongPrefix n r a)
    (fun _ : Graph=>(0:ℝ)) (fun G=>|ordinaryNativeSignedLinearDrift n base q₀ i G|)
    (fun _=>abs_nonneg _) i 0 (physicalCompleteGraph n)
  rwa [ordinary_guarded_zero_score] at h

/-- Exact expected sum of the original stopped absolute signed
compensator on the accepted .25→.15 subinterval. -/
theorem eventually_ordinary_actual_thick_absolute_compensator {a v : ℝ}
    (ha : 0<a) (ha' : a/4≤2*sharedCutEta) (hv : 0<v)
    (hv' : v≤canonicalBFLGamma/10000) (r : ℕ) (base : Offer) :
    ∀ᶠ n : ℕ in atTop,
      (∑ i∈ordinaryThickBand n,ordinaryNativeGuardedAbsoluteDrift n r a base
        (ordinaryNominalCenter n) i)≤
        4000*(n:ℝ)^(59/40+1/500+1000*v)+7296*(n:ℝ)^(-6:ℝ) := by
  filter_upwards [off_thick_actual_absolute_price ha ha' hv hv' r,
    eventually_ordinary_native_old_absolute_step_crude ha ha',
    eventually_ordinary_actual_add_sharp_guard 10 (by norm_num),
    eventually_ge_atTop (12:ℕ)] with n hSharp hCrude hLost hn
  have hn₁ : 1≤n := by omega
  have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hJ := (ordinary_actual_quarter_join_order n hn₁).2
  let E := 7296*(n:ℝ)^(-8:ℝ)
  have hCorrection :
      (2432*(n:ℝ)^2)*(3*(n:ℝ)^(-10:ℝ))=E := by
    calc
      _ = 7296*((n:ℝ)^2*(n:ℝ)^(-10:ℝ)) := by ring
      _ = E := by unfold E; rw [←Real.rpow_natCast (n:ℝ) 2,←Real.rpow_add hN]; norm_num
  have hPaid (i : ℕ) (hi : i∈ordinaryThickBand n) :
      ordinaryNativeGuardedAbsoluteDrift n r a base (ordinaryNominalCenter n) i≤
        offThickActualDebitPrice n i v+E := by
    have hiJ : i<ordinaryQuarterJoin n := (Finset.mem_Ico.mp hi).2
    have hiH : i≤lowerCommonSteps n := hiJ.le.trans hJ
    have hLocal (G : Graph) (hg : ordinaryThickGood n r a i G) :
        |ordinaryNativeSignedLinearDrift n base (ordinaryNominalCenter n) i G|≤
          offThickActualDebitPrice n i v :=
      hSharp i hiJ G ((ordinary_thick_good_iff_off_thick_physical_guard n r i a G).mp hg) base
    have hLoss : prob (actualRankLaw (physicalCompleteOffers n)) (ordinarySharpLostOnRank n r a i)≤
        3*(n:ℝ)^(-10:ℝ) := hLost i hiH r a
    have h := ordinary_guarded_host_le_sharp_plus_failure n r i a
      (fun G=>|ordinaryNativeSignedLinearDrift n base (ordinaryNominalCenter n) i G|)
      (offThickActualDebitPrice n i v) (2432*(n:ℝ)^2)
      (ordinary_thick_actual_price_nonnegative n i v) hLocal (hCrude r i hiH base)
    unfold ordinaryNativeGuardedAbsoluteDrift
    exact h.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hLoss (by positivity)) _).trans_eq
      (congrArg (fun x=>offThickActualDebitPrice n i v+x) hCorrection))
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
  calc
    _ ≤ ∑ i∈ordinaryThickBand n,(offThickActualDebitPrice n i v+E) := sum_le_sum hPaid
    _ ≤ _ := by
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
      exact add_le_add (ordinary_thick_actual_price_sum n hn v) hError

theorem ordinary_actual_thick_absolute_compensator_tendsto {a v : ℝ}
    (ha : 0<a) (ha' : a/4≤2*sharedCutEta) (hv : 0<v)
    (hv' : v≤canonicalBFLGamma/10000) (r : ℕ) (base : Offer) :
    Tendsto (fun n=>(∑ i∈ordinaryThickBand n,
      ordinaryNativeGuardedAbsoluteDrift n r a base (ordinaryNominalCenter n) i)/
      (n:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  let z : ℝ := 59/40+1/500+1000*v
  have hTop : (59/40+1/500+1000*(canonicalBFLGamma/10000):ℝ)<3/2 := by
    norm_num [canonicalBFLGamma,canonicalBFLM]
  have hz : z<3/2 := by unfold z; linarith only [hTop,hv']
  apply ordinary_band_series_tendsto_power ordinaryThickBand
    (fun n i=>ordinaryNativeGuardedAbsoluteDrift n r a base (ordinaryNominalCenter n) i)
    11296 z hz
  · exact Eventually.of_forall fun n=>sum_nonneg (fun i _=>
      ordinary_native_guarded_absolute_drift_nonnegative n r a base (ordinaryNominalCenter n) i)
  · filter_upwards [eventually_ordinary_actual_thick_absolute_compensator ha ha' hv hv' r base,
      eventually_ge_atTop (1:ℕ)] with n h n₁
    have hN : (1:ℝ)≤n := by exact_mod_cast n₁
    have hPow : (n:ℝ)^(-6:ℝ)≤(n:ℝ)^z :=
      Real.rpow_le_rpow_of_exponent_le hN (by unfold z; linarith only [hv])
    exact h.trans (by
      change 4000*(n:ℝ)^z+7296*(n:ℝ)^(-6:ℝ)≤11296*(n:ℝ)^z
      linarith only [hPow])

#print axioms eventually_ordinary_actual_thick_absolute_compensator
#print axioms ordinary_actual_thick_absolute_compensator_tendsto
end
end JSP960.TrueFourCycle

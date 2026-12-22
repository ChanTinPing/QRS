module

public import TrueFourCycleSameMOrdinaryDebitBandTails
public import BookJointSurvivalCanonicalFailure
@[expose] public section

/-! The owners price the full signed drift on a sharper joint guard.
The original stopped debit retains its old guard. Pay the difference
on one original accepted law, with no stochastic independence premise. -/
namespace JSP960.TrueFourCycle
open Finset Real Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.GlobalRankLaw JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators Topology
noncomputable section

def ordinaryNativeSharpStepLower (n r : ℕ) (a : ℝ) (base : Offer) (q₀ : ℝ)
    (i : ℕ) (B : ℝ) : Prop :=
  0≤B ∧ ∀ G : Graph,ordinaryThickGood n r a i G →
    -B≤ordinaryNativeSignedLinearDrift n base q₀ i G

def ordinarySharpLostOnRank (n r : ℕ) (a : ℝ) (i : ℕ)
    (z : ActualRank (physicalCompleteOffers n)) : Bool :=
  actualRankGate (physicalCompleteOffers n) i (physicalCompleteGraph n)
    (degreeGateStrongPrefix n r a) z &&
    !actualRankGate (physicalCompleteOffers n) i (physicalCompleteGraph n)
      (ordinaryThickGood n r a) z

set_option maxHeartbeats 700000 in
/-- Pay only the old-but-not-sharp event on the actual rank. The
predicate loss is multiplied by one deterministic crude debit cap. -/
theorem ordinary_native_guarded_debit_le_sharp_plus_failure
    (n r i : ℕ) (a : ℝ) (base : Offer) (q₀ B C : ℝ)
    (hSharp : ordinaryNativeSharpStepLower n r a base q₀ i B)
    (hCrude : ordinaryNativeStepLower n r a base q₀ i C) :
    ordinaryNativeGuardedDebit n r a base q₀ i≤B+C*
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
  change guardedHostMean T O (ordinaryNativeNegativeDebit n base q₀ i) i 0 G≤
    B+C*prob (actualRankLaw T) (ordinarySharpLostOnRank n r a i)
  rw [hRank,t4_guarded_mean_eq_prefix_value,prefixValue_eq_mixed_expectation]
  change mean Q (fun w=>if traceGood O 0 G w then ordinaryNativeNegativeDebit n base q₀ i (host G w) else 0)≤_
  have hPoint (w : PrefixTrace i) :
      (if traceGood O 0 G w then ordinaryNativeNegativeDebit n base q₀ i (host G w) else 0)≤
        B+C*bit (loss w) := by
    by_cases hO : traceGood O 0 G w
    · rw [ite_eq_left hO]
      by_cases hS : traceGood S 0 G w
      · have hAt : S i (host G w) := by
          simpa only [Nat.zero_add] using native_c4_trace_endpoint S w hS
        have hD := hSharp.2 (host G w) hAt
        rw [ordinary_native_negative_debit_eq]
        have hZ : loss w=false := by simp [loss,hO,hS]
        rw [hZ]
        change _≤B+C*0
        rw [mul_zero,add_zero]
        exact max_le hSharp.1 (by linarith only [hD])
      · have hAt : O i (host G w) := by
          simpa only [Nat.zero_add] using native_c4_trace_endpoint O w hO
        have hD := hCrude.2 (host G w) hAt
        rw [ordinary_native_negative_debit_eq]
        have hZ : loss w=true := by simp [loss,hO,hS]
        rw [hZ]
        change _≤B+C*1
        rw [mul_one]
        exact (max_le hCrude.1 (by linarith only [hD])).trans (le_add_of_nonneg_left hSharp.1)
    · rw [ite_eq_right hO]
      have hZ : loss w=false := by simp [loss,hO]
      simpa only [hZ,bit,Bool.false_eq_true,ite_false,mul_zero,add_zero] using hSharp.1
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
theorem eventually_ordinary_native_old_step_crude {a : ℝ} (ha : 0<a)
    (ha' : a/4≤2*sharedCutEta) :
    ∀ᶠ n : ℕ in atTop,∀ r i : ℕ,i≤lowerCommonSteps n → ∀ base : Offer,
      ordinaryNativeStepLower n r a base (ordinaryNominalCenter n) i (2432*(n:ℝ)^2) := by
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
  refine ⟨hC,?_⟩
  intro G hGood
  obtain ⟨hq,hqCap⟩ := ordinary_nominal_center_window_caps hn
  let T := liveProposals (physicalCompleteOffers n) G
  let F (t : Offer) := ordinaryPrivateLinearJump n base (ordinaryNominalCenter n) G t
  have hEntry (t : Offer) (ht : t∈T) : -C≤F t := by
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
    linarith only [hE'.2,hD'.1,mul_le_mul_of_nonneg_left hN₂ (by norm_num : (0:ℝ)≤384)]
  change -C≤(∑ t∈T,F t)/(T.card:ℝ)
  by_cases hT : T.Nonempty
  · have hT' : 0<(T.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hT
    apply (le_div_iff₀ hT').mpr
    have hU := Finset.sum_le_sum (s:=T) (fun t ht=>hEntry t ht)
    calc
      (-C)*(T.card:ℝ)=(∑ _t∈T,-C) := by simp [nsmul_eq_mul,mul_comm]
      _≤_ := hU
  · simp [Finset.not_nonempty_iff_eq_empty.mp hT,hC]

#print axioms ordinary_native_guarded_debit_le_sharp_plus_failure
#print axioms eventually_ordinary_native_old_step_crude
end
end JSP960.TrueFourCycle

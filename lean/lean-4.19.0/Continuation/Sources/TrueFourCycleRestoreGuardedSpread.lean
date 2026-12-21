module

public import BookPrivateCavitySameMStaticPositiveT4Asym
public import BookJointSurvivalPrefixGuard
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.SpreadFromGuard JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.CodegreeMomentAssembly JSP960.BookSingleSurvival.PrefixMixture
open scoped Topology Classical
noncomputable section

abbrev restorePrefixLaw (n : ℕ) :=
  prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)

def restoreGuardedSeed (n : ℕ) (a : ℝ) (F : Finset Edge) :
    PrefixTrace (lowerCommonSteps n) → Bool :=
  bareSeed (host (physicalCompleteGraph n))
    (fun w => decide (traceGood (t4ActualGood n a) 0 (physicalCompleteGraph n) w)) F

theorem restore_guarded_seed_exact (n : ℕ) (a : ℝ) (F : Finset Edge) :
    prob (restorePrefixLaw n) (restoreGuardedSeed n a F) =
      guardedSeedSurvival (physicalCompleteOffers n) F (t4ActualGood n a)
        (lowerCommonSteps n) 0 (physicalCompleteGraph n) :=
  prefix_bareSeed_eq_stopped_spread _ _ _ _ _ _

theorem restore_guarded_seed_union (n : ℕ) (a : ℝ) (F G : Finset Edge)
    (w : PrefixTrace (lowerCommonSteps n)) :
    (restoreGuardedSeed n a F w && restoreGuardedSeed n a G w) =
      restoreGuardedSeed n a (F∪G) w := by
  by_cases hw : traceGood (t4ActualGood n a) 0 (physicalCompleteGraph n) w <;>
    simp [restoreGuardedSeed,bareSeed,hw,Finset.union_subset_iff,Bool.decide_and]

theorem restore_cut_fraction_eq (n : ℕ) :
    t4CutP n = (lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ))/lowerCommonM₀ n := rfl

theorem restore_cut_fraction_bounds (n : ℕ) (hn : 12 ≤ n) :
    1/Real.sqrt (n:ℝ) ≤ t4CutP n ∧ 0 < t4CutP n ∧ t4CutP n ≤ 1 := by
  have hEta : 0 ≤ sharedCutEta := by norm_num [sharedCutEta]
  have hEta' : sharedCutEta ≤ 1/2 := by norm_num [sharedCutEta]
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have h := integer_cut_polynomial_corridor hEta hEta' hn
  have hS : 1/Real.sqrt (n:ℝ) = (n:ℝ)^(-((1:ℝ)/2)) := by
    rw [one_div,Real.sqrt_eq_rpow,Real.rpow_neg hn0.le]
  have hp : 1/Real.sqrt (n:ℝ) ≤ t4CutP n := by
    rw [hS]
    exact (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith : -((1:ℝ)/2)≤sharedCutEta-1/2)).trans h.1
  refine ⟨hp,(div_pos (by norm_num) (Real.sqrt_pos.mpr hn0)).trans_le hp,?_⟩
  rw [restore_cut_fraction_eq]
  have hm : 0<lowerCommonM₀ n := by
    rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
    exact_mod_cast Nat.choose_pos (by omega : 2≤n)
  exact (div_le_one hm).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) (lowerCommonSteps n)])

set_option maxHeartbeats 700000 in
/-- Relative finite support spread on the literal accepted-prefix law. Unlike a terminal positive
    template bound, it applies to supports containing triangles. -/
theorem restore_actual_prefix_upper_fixed {a : ℝ} (ha : 0<a) (ε : ℝ) (hε : 0<ε) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ F : Finset Edge, F.card≤k →
      prob (restorePrefixLaw n) (restoreGuardedSeed n a F) ≤ (1+ε)*(t4CutP n)^F.card := by
  let cap (n : ℕ) := k+6*t4Depth 0 n+1
  let Y (n : ℕ) := (n:ℝ)^(2*sharedCutEta)
  let δ (n : ℕ) := (n:ℝ)^(-a)
  have hSpread := t4_cut_spread_limit ha 0 (by norm_num) k
  have hUp := hSpread.2.eventually (Iio_mem_nhds (show (1:ℝ)<1+ε by linarith))
  filter_upwards [hSpread.1,hUp,eventually_ge_atTop (12:ℕ)] with n hLoss hS hn
  intro F hF
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hCorr := wheel_integerCut_corridor hn (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) (lowerCommonSteps n) le_rfl
  rw [←wheel_completeMass_choose,←lowerCommonM₀_matches_completeMass] at hCorr
  have hm : 0<lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ) :=
    (div_pos (Real.rpow_pos_of_pos hn0 _) (by norm_num)).trans_le hCorr.1
  have hY : 0<Y n := Real.rpow_pos_of_pos hn0 _
  have hδ : 0≤δ n := Real.rpow_nonneg hn0.le _
  have hs := uniform_spread_from_tracking (physicalCompleteOffers n) (t4ActualGood n a)
    (physicalCompleteGraph n) (cap n) (lowerCommonSteps n) (lowerCommonM₀ n) (Y n) (δ n)
    hm hY hδ hLoss (fun i G hG=>t4_actual_good_rows n hn a i G hG)
    F (by dsimp [cap]; omega)
  rw [restore_guarded_seed_exact]
  rw [restore_cut_fraction_eq]
  apply hs.trans
  apply mul_le_mul_of_nonneg_right hS.le
  exact pow_nonneg (by rw [←restore_cut_fraction_eq]; exact (restore_cut_fraction_bounds n hn).2.1.le) _

set_option maxHeartbeats 700000 in
theorem restore_actual_prefix_lower_five {a : ℝ} (ha : 0<a) (haΓ : a < canonicalBFLGamma)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ F : Finset Edge, F.card=5 →
      (∀ e∈F, e∈physicalCompleteGraph n) →
      (1-ε)*(t4CutP n)^5 ≤ prob (restorePrefixLaw n) (restoreGuardedSeed n a F) := by
  have hr := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hD := ((tendsto_rpow_neg_atTop ha).comp hr).eventually (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
  have hCap := t4_cut_beta_log_limit ha 5
  have hRel := hCap.2.eventually (Ioi_mem_nhds (show 1-ε/2<(1:ℝ) by linarith))
  have hTiny := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1 by norm_num)).comp hr).const_mul (5:ℝ)
  have hTiny' := hTiny.eventually (Iio_mem_nhds (show 5*0<ε/2 by linarith))
  filter_upwards [hD,hCap.1,hRel,hTiny',t4_actual_good_pass ha haΓ 6 (by norm_num),
    eventually_ge_atTop (12:ℕ)] with n hD hSmall hR hT hpGood hn
  intro F hF hFstart
  have n0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have n1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  let p := t4CutP n
  have hp : 0<p := (restore_cut_fraction_bounds n hn).2.1
  have hInv : (n:ℝ)^(-1:ℝ)≤p := by
    have hCorr := integer_cut_polynomial_corridor
      (show 0≤sharedCutEta by norm_num [sharedCutEta])
      (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hn
    exact (Real.rpow_le_rpow_of_exponent_le n1 (by norm_num [sharedCutEta] :
      (-1:ℝ) ≤ sharedCutEta-1/2)).trans hCorr.1
  have hNeg : (n:ℝ)^(-6:ℝ) = (n:ℝ)^(-1:ℝ)*((n:ℝ)^(-1:ℝ))^5 := by
    rw [←Real.rpow_natCast,←Real.rpow_mul n0.le,←Real.rpow_add n0]
    norm_num
  have hPay : 5*(n:ℝ)^(-6:ℝ) ≤ (ε/2)*p^5 := by
    rw [hNeg,←mul_assoc]
    have ht : 5*(n:ℝ)^(-1:ℝ)<ε/2 := hT
    exact mul_le_mul ht.le (pow_le_pow_left₀ (Real.rpow_nonneg n0.le _) hInv _)
      (pow_nonneg (Real.rpow_nonneg n0.le _) _) (by positivity)
  have hExp : (1-ε/2)*p^5 ≤ p^(t4CutAlpha a 5 n) := by
    exact (lt_div_iff₀ (pow_pos hp _)).mp hR |>.le
  have hb : 3*((F.card:ℝ)*((1+(n:ℝ)^(-a))/(1-(n:ℝ)^(-a))))/t4CutM n<1 := by
    rw [hF]
    exact hSmall.trans_lt (by norm_num)
  have hLo := t4_actual_guarded_seed_lower n hn a F hFstart hD (5*(n:ℝ)^(-6:ℝ)) hpGood hb
  rw [←restore_cut_fraction_eq,hF] at hLo
  change p ^ t4CutAlpha a 5 n - 5*(n:ℝ)^(-6:ℝ) ≤ _ at hLo
  rw [restore_guarded_seed_exact]
  linarith only [hLo,hPay,hExp]

end
end JSP960.TrueFourCycle

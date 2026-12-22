module

public import TrueFourCycleSameMOrdinaryNominalWindow
public import TrueFourCycleEffectiveProxyForecastNativeFinish
public import TrueFourCycleEffectiveSignedResourceProxyPathActualDirectDebtAtForecast
@[expose] public section

/-! Source-only shortest ordinary OFF rank endpoint. The conditional
private comparison is at q_H, not q0; the ON/OFF change is a separate
literal four-factor debt. No adjacent, high, or restore inputs enter. -/
namespace JSP960.TrueFourCycle
open Finset Set Real Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly
open JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology
noncomputable section

theorem ordinary_conditional_cycle_good_has_exact_guard
    (n r W : ℕ) (v C : ℝ) (ξ : ActualRank (physicalCompleteOffers n))
    (h : ¬effectiveProxyConditionalCycleRankBad n r W v C ξ) :
    traceGood (degreeGateStrongPrefix n r nativeC4CutA) 0 (physicalCompleteGraph n)
      (t4ActualPrefixTrace n ξ) :=
  not_not.mp (fun hGuard=>h (Or.inl (Or.inr (Or.inl hGuard))))

theorem ordinary_forecast_rank_off_exact (n : ℕ)
    (ξ : ActualRank (physicalCompleteOffers n)) :
    let h := t4ActualPrefixTrace n ξ
    let q := nativeC4PrefixPredictedDensity n ξ
    cycleFold (nativeRimIndependentOff (n:=n) (physicalCompleteOffers n) (t4ActualPrefixHost n ξ) q) =
      nativeC4DirectIndependentDebt n (physicalCompleteOffers n) (rawProxyHost n h) q+
        8*signedC4 (signedCenter (effectiveProxyActualConditionalMatrix n h) q) := by
  intro h q
  have hON := effective_proxy_independent_on_is_conditional_cycle n h q
  change cycleFold (nativeRimIndependentOff (n:=n) (physicalCompleteOffers n) (rawProxyHost n h) q)=_
  unfold nativeC4DirectIndependentDebt
  rw [←hON]
  ring

set_option maxHeartbeats 900000 in
theorem ordinary_actual_independent_off_forecast_rank_tail (base : Offer)
    (hDebit : ∀ r : ℕ, ordinaryPostQuarterDebitSmall r nativeC4CutA base)
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n))
      (fun ξ=>decide (cycleFold (nativeRimIndependentOff (n:=n) (physicalCompleteOffers n)
        (t4ActualPrefixHost n ξ) (nativeC4PrefixPredictedDensity n ξ)) <
          -(ε*(n:ℝ)^(3/2:ℝ))))) atTop (𝓝 0) := by
  classical
  let v : ℝ := canonicalBFLGamma/10000
  let e : ℝ := ε/25
  have hv : 0<v := by norm_num [v,canonicalBFLGamma,canonicalBFLM]
  have hv' : v≤canonicalBFLGamma/10000 := le_rfl
  have he : 0<e := by unfold e; positivity
  have ha' : nativeC4CutA/4≤2*sharedCutEta := by
    norm_num [nativeC4CutA,canonicalBFLError,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  obtain ⟨W,r,C,_,hRank,hTrue⟩ := effective_proxy_actual_conditional_cycle_whp hv hv'
  have hNom := ordinary_actual_nominal_private_guarded_tail native_c4_cut_a_pos ha' hv hv'
    r base (hDebit r) e he
  have hRec := effective_proxy_native_forecast_recenter_whp base e he
  have hDebt := effective_proxy_actual_direct_debt_forecast_small e he
  have hLim := hRank.add (hNom.add (hRec.add hDebt))
  simp only [add_zero] at hLim
  refine squeeze_zero' (Eventually.of_forall (fun n=>?_)) ?_ hLim
  · unfold prob
    exact sum_nonneg fun ξ hξ=>mul_nonneg ((actualRankLaw _).weight_nonneg ξ hξ)
      (by unfold bit; split <;> norm_num)
  · filter_upwards [hTrue e he] with n hTrue
    let T := physicalCompleteOffers n
    let P := actualRankLaw T
    let N := (n:ℝ)
    let u := e*N^(3/2:ℝ)
    let h (ξ : ActualRank T) := t4ActualPrefixTrace n ξ
    let H (ξ : ActualRank T) := t4ActualPrefixHost n ξ
    let q (ξ : ActualRank T) := nativeC4PrefixPredictedDensity n ξ
    let J₀ (ξ : ActualRank T) := ordinaryPrivateC4 n base (ordinaryNominalCenter n) (H ξ)
    let J₁ (ξ : ActualRank T) := ordinaryPrivateC4 n base (q ξ) (H ξ)
    let J₂ (ξ : ActualRank T) := signedC4 (signedCenter (effectiveProxyActualConditionalMatrix n (h ξ)) (q ξ))
    let debt (ξ : ActualRank T) := nativeC4DirectIndependentDebt n T (rawProxyHost n (h ξ)) (q ξ)
    let F (ξ : ActualRank T) := decide (effectiveProxyConditionalCycleRankBad n r W v C ξ)
    let G := ordinaryNativePrefixPrivateBad n r (lowerCommonSteps n) nativeC4CutA base
      (ordinaryNominalCenter n) u
    let I (ξ : ActualRank T) := decide (u < |J₁ ξ-J₀ ξ|)
    let D (ξ : ActualRank T) := decide (u < |debt ξ|)
    let U (ξ : ActualRank T) := decide (cycleFold (nativeRimIndependentOff (n:=n) T (H ξ) (q ξ)) <
      -(ε*N^(3/2:ℝ)))
    change prob P U ≤ prob P F+(prob P G+(prob P I+prob P D))
    refine (prob_mono_on P U (fun ξ=>F ξ || (G ξ || (I ξ || D ξ))) ?_).trans ?_
    · intro ξ _ hBad
      apply Bool.eq_true_of_not_eq_false
      intro hz
      simp only [Bool.or_eq_false_iff] at hz
      have hGd : ¬effectiveProxyConditionalCycleRankBad n r W v C ξ :=
        of_decide_eq_false hz.1
      have hGuard := ordinary_conditional_cycle_good_has_exact_guard n r W v C ξ hGd
      have h₀ : -u≤J₀ ξ := le_of_not_gt fun hn=>by
        have hs : G ξ=true := decide_eq_true ⟨hGuard,hn⟩
        exact Bool.noConfusion (hs.symm.trans hz.2.1)
      have h₁ : -u≤J₁ ξ-J₀ ξ := (abs_le.mp (le_of_not_gt (of_decide_eq_false hz.2.2.1))).1
      have hD : -u≤debt ξ := (abs_le.mp (le_of_not_gt (of_decide_eq_false hz.2.2.2))).1
      have h₂ : J₁ ξ-u≤J₂ ξ := hTrue ξ hGd base
      have hEq : cycleFold (nativeRimIndependentOff (n:=n) T (H ξ) (q ξ))=debt ξ+8*J₂ ξ :=
        ordinary_forecast_rank_off_exact n ξ
      have hB : cycleFold (nativeRimIndependentOff (n:=n) T (H ξ) (q ξ)) <
          -(ε*N^(3/2:ℝ)) := of_decide_eq_true hBad
      have hScale : ε*N^(3/2:ℝ)=25*u := by unfold u e; ring
      linarith only [h₀,h₁,hD,h₂,hEq,hB,hScale]
    · exact (finite_prob_or_bound P F _).trans (add_le_add_right
        ((finite_prob_or_bound P G _).trans (add_le_add_right (finite_prob_or_bound P I D) _)) _)

#print axioms ordinary_conditional_cycle_good_has_exact_guard
#print axioms ordinary_forecast_rank_off_exact
#print axioms ordinary_actual_independent_off_forecast_rank_tail
end
end JSP960.TrueFourCycle

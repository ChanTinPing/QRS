module

public import TrueFourCycleSameMOrdinaryAbsoluteWindow
public import TrueFourCycleSameMOrdinarySignedPathInnovation
@[expose] public section

/-! Source only. An absolute tail for the cumulative signed
compensator can be used directly on the original accepted trace. -/
namespace JSP960.TrueFourCycle
open Finset Real Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.JointRankLaw
open JSP960.BookSingleSurvival.RankPermutation JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators Topology
noncomputable section

def ordinaryNativeSignedWindowPathBad (n r A K : ℕ) (a : ℝ) (base : Offer)
    (q₀ t : ℝ) (z : ActualRank (physicalCompleteOffers n)) : Bool :=
  let G := physicalCompleteGraph n
  let w := acceptedTrace K (scan G (rankList z)).2
  decide (traceGood (degreeGateStrongPrefix n r a) 0 G w ∧
    t< |∑ i∈range K,if A≤ i then ordinaryNativeSignedLinearDrift n base q₀ i
      (ordinaryTraceHostAt i G w) else 0|)

set_option maxHeartbeats 1400000 in
theorem eventually_ordinary_actual_absolute_tail_of_signed_path {a v : ℝ}
    (ha : 0<a) (ha' : a/4≤2*sharedCutEta) (hv : 0<v)
    (hv' : v≤canonicalBFLGamma/10000) :
    ∀ᶠ n : ℕ in atTop,∀ r A K : ℕ,A≤K → K≤lowerCommonSteps n →
      ∀ (base : Offer) (q₀ : ℝ),0≤q₀ → q₀*√(n:ℝ)≤4 →
      ∀ (start u t : ℝ),0<u →
        prob (actualRankLaw (physicalCompleteOffers n))
          (ordinaryNativePrefixPrivateAbsoluteBad n r K a base q₀
            (start+u+t+384*(n:ℝ)^(3/2-sharedCutEta+64*v))) ≤
        prob (actualRankLaw (physicalCompleteOffers n))
          (ordinaryNativePrefixPrivateAbsoluteBad n r A a base q₀ start)+
        (4194304*(n:ℝ)^(5/2-sharedCutEta+128*v)/u^2+
          prob (actualRankLaw (physicalCompleteOffers n))
            (ordinaryNativeSignedWindowPathBad n r A K a base q₀ t)) := by
  filter_upwards [eventually_ordinary_actual_jump_and_taylor ha ha' hv hv',
    eventually_ge_atTop (12:ℕ)] with n hSteps hn
  intro r A K hAK hKH base q₀ hq hqx start u t hu
  let T := physicalCompleteOffers n
  let G := physicalCompleteGraph n
  let O := degreeGateStrongPrefix n r a
  let act := fun i S=>O i S ∧ (liveProposals T S).Nonempty
  let J := ordinaryPrivateC4 n base q₀
  let f := ordinaryWindowJump A J
  let b := ordinaryNativeTaylorCost n v
  let j := ordinaryNativeBracketCost n v
  let jA (i : ℕ) := if A≤ i then j i else 0
  let E := 384*(n:ℝ)^(3/2-sharedCutEta+64*v)
  let ea (i : ℕ) (S : Graph) := if A≤ i then ordinaryNativeSignedLinearDrift n base q₀ i S else 0
  let w (z : ActualRank T) := acceptedTrace K (scan G (rankList z)).2
  let e := (Fintype.equivFin (BookSingleSurvival.Catalog.OfferType T.toList)).symm
  have hAct : act=O := by
    funext i S
    exact propext (ordinary_private_strong_live n r hn a ha i S)
  have hb (i : ℕ) : 0≤b i := by unfold b ordinaryNativeTaylorCost sharedBFLD; positivity
  have hj (i : ℕ) : 0≤j i := by unfold j ordinaryNativeBracketCost sharedBFLD; positivity
  have hjA (i : ℕ) : 0≤jA i := by unfold jA; split <;> simp [hj]
  have hJ (i : ℕ) (S : Graph) (hg : O i S) (τ : Offer) (hτ : τ∈liveProposals T S) :
      (f i S τ)^2≤jA i := by
    by_cases hi : A≤ i
    · have hf : f i S τ=J (removeOffer S τ)-J S := by simp [f,ordinaryWindowJump,hi]
      have hjA' : jA i=j i := by simp [jA,hi]
      rw [hf,hjA']
      have hN := (hSteps r i S hg base q₀ hq hqx τ hτ).2
      have hh : 0≤sharedBFLD n i := by unfold sharedBFLD; positivity
      rw [←sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) hN 2).trans_eq ?_
      unfold j ordinaryNativeBracketCost
      rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0≤(n:ℝ)),Real.sq_sqrt hh]
      ring
    · simp [f,ordinaryWindowJump,jA,hi]
  have hPay (i : ℕ) (S : Graph) (hg : O i S) (hLive : (liveProposals T S).Nonempty) :
      |ordinaryLiveMean T f i S-ea i S|≤b i := by
    by_cases hi : A≤ i
    · let L := liveProposals T S
      let W : Offer→ℝ := fun τ=>J (removeOffer S τ)-J S-ordinaryPrivateLinearJump n base q₀ S τ
      have hEq :
         ordinaryLiveMean T f i S-ea i S=(∑ τ∈L,W τ)/(L.card:ℝ) := by
        unfold ordinaryLiveMean f ordinaryWindowJump ea
        simp only [ite_eq_left hi,ordinaryNativeSignedLinearDrift,ordinaryLiveMean,W,L,T,
          Finset.sum_sub_distrib,sub_div]
      rw [hEq]
      exact ordinary_thick_box_mean_abs L hLive W (b i)
        (fun τ hτ=>(hSteps r i S hg base q₀ hq hqx τ hτ).1)
    · simpa [ordinaryLiveMean,f,ordinaryWindowJump,ea,hi] using hb i
  have hBracket : (∑ i∈range K,jA i)≤4194304*(n:ℝ)^(5/2-sharedCutEta+128*v) :=
    (sum_le_sum (fun i (_ : i∈range K)=>by unfold jA; split <;> simp [hj])).trans
      ((sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hKH) (fun i _ _=>hj i)).trans
        (ordinary_actual_cumulative_cost n hn v).2)
  have hTaylor : (∑ i∈range K,b i)≤E :=
    (sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hKH) (fun i _ _=>hb i)).trans
      (ordinary_actual_cumulative_cost n hn v).1
  let L (z : ActualRank T) := ordinaryStoppedScalar T O (fun i S _=>ordinaryLiveMean T f i S) 0 G 0 (w z)
  let S (z : ActualRank T) := ∑ i∈range K,ea i (ordinaryTraceHostAt i G (w z))
  let R (z : ActualRank T) := ordinaryStoppedScalar T O f 0 G 0 (w z)
  let A₁ (z : ActualRank T) := ordinaryNativePrefixPrivateAbsoluteBad n r A a base q₀ start z
  let A₂ (z : ActualRank T) := decide (traceGood act 0 G (w z) ∧ u+(t+E)< |R z|)
  let A₃ (z : ActualRank T) := decide (traceGood act 0 G (w z) ∧ t+E< |L z|)
  let A₄ (z : ActualRank T) := ordinaryNativeSignedWindowPathBad n r A K a base q₀ t z
  have hL (z : ActualRank T) (hz : traceGood act 0 G (w z)) : |L z-S z|≤E := by
    unfold L S
    rw [ordinary_stopped_host_score_eq_accepted_sum T O _ K 0 G (w z) 0 hz,zero_add]
    simp only [Nat.zero_add]
    rw [←Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i hi=>?_)).trans hTaylor)
    have hStage : act i (ordinaryTraceHostAt i G (w z)) := by
      have H := ordinary_actual_accepted_guard_prefix act K i 0 (mem_range.mp hi).le G
        (scan G (rankList z)).2 hz
      rw [ordinary_trace_hostAt_accepted K i (mem_range.mp hi).le]
      simpa only [Nat.zero_add] using native_c4_trace_endpoint act _ H
    exact hPay i _ hStage.1 hStage.2
  have hA₃ : prob (actualRankLaw T) A₃≤prob (actualRankLaw T) A₄ := by
    apply prob_mono_on
    intro z _ hz
    have h : traceGood act 0 G (w z) ∧ t+E< |L z| := of_decide_eq_true hz
    have hTri := abs_add_le (L z-S z) (S z)
    rw [sub_add_cancel] at hTri
    apply decide_eq_true
    refine ⟨?_,show t< |S z| by linarith only [h.2,hTri,hL z h.1]⟩
    simpa only [hAct] using h.1
  have hA₂ : prob (actualRankLaw T) A₂≤(∑ i∈range K,jA i)/u^2+
      prob (actualRankLaw T) A₃ :=
    ordinary_actual_stopped_raw_rank_absolute_of_signed_path T O f K G
      (completeInitial_nodup n) jA hjA hJ e (v:=t+E) hu
  have hWhole :
      prob (actualRankLaw T) (ordinaryNativePrefixPrivateAbsoluteBad n r K a base q₀ (start+u+t+E))≤
      prob (actualRankLaw T) A₁+prob (actualRankLaw T) A₂ := by
    apply ordinary_finite_prob_union_of_imp
    intro z hz
    have h : traceGood O 0 G (w z) ∧ start+u+t+E< |J (host G (w z))| :=
      of_decide_eq_true hz
    let wA := acceptedTrace A (scan G (rankList z)).2
    have hActGood : traceGood act 0 G (w z) := by simpa only [hAct] using h.1
    have hA : traceGood O 0 G wA :=
      ordinary_actual_accepted_guard_prefix O K A 0 hAK G (scan G (rankList z)).2 h.1
    by_cases hStart : start< |J (host G wA)|
    · exact Or.inl (decide_eq_true ⟨hA,hStart⟩)
    · apply Or.inr
      apply decide_eq_true
      refine ⟨hActGood,?_⟩
      have H := ordinary_window_trace_telescopes T O A J K 0 G (w z) 0 hActGood
      rw [Nat.sub_zero,ordinary_trace_hostAt_accepted K A hAK,zero_add] at H
      change R z=J (host G (w z))-J (host G wA) at H
      have hTri := abs_add_le (R z) (J (host G wA))
      rw [H,sub_add_cancel,←H] at hTri
      linarith only [h.2,hTri,le_of_not_gt hStart]
  exact hWhole.trans (add_le_add_right (hA₂.trans
    (add_le_add (div_le_div_of_nonneg_right hBracket (sq_nonneg u)) hA₃)) _)

#print axioms eventually_ordinary_actual_absolute_tail_of_signed_path
end
end JSP960.TrueFourCycle

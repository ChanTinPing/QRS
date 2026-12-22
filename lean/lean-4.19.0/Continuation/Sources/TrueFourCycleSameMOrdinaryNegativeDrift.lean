module

public import TrueFourCycleSameMOrdinaryCumulativeBudget
@[expose] public section

/-! Source-only one exact unsigned debit interface. Only take negative
part AFTER all signed root/triangle terms for the same host are summed.
Cross-host signs are not used in the rank tail. -/
namespace JSP960.TrueFourCycle
open Finset Real Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.JointRankLaw
open JSP960.BookSingleSurvival.RankPermutation JSP960.CodegreeMomentAssembly
open scoped Classical Topology BigOperators
noncomputable section

def ordinaryNativeNegativeDebit (n : ℕ) (base : Offer) (q₀ : ℝ) (i : ℕ) (G : Graph) : ℝ :=
  max 0 (-ordinaryLiveMean (physicalCompleteOffers n)
    (fun _ S t=>ordinaryPrivateLinearJump n base q₀ S t) i G)

def ordinaryNativeAccumulatedDebit (n r : ℕ) (a : ℝ) (base : Offer) (q₀ : ℝ) : ℝ :=
  ∑ i∈Finset.range (lowerCommonSteps n),guardedHostMean (physicalCompleteOffers n)
    (degreeGateStrongPrefix n r a) (ordinaryNativeNegativeDebit n base q₀ i) i 0 (physicalCompleteGraph n)

set_option maxHeartbeats 1000000 in
theorem eventually_ordinary_fixed_center_rank_negative_debit {a v : ℝ} (ha : 0<a)
    (ha' : a/4≤2*sharedCutEta) (hv : 0<v) (hv' : v≤canonicalBFLGamma/10000) :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ (base : Offer) (q₀ : ℝ),0≤q₀ → q₀*√(n:ℝ)≤4 →
      ∀ u : ℝ,0<u →
        prob (actualRankLaw (physicalCompleteOffers n)) (fun z=>
          let w := acceptedTrace (lowerCommonSteps n) (scan (physicalCompleteGraph n) (rankList z)).2
          decide (traceGood (degreeGateStrongPrefix n r a) 0 (physicalCompleteGraph n) w ∧
            ordinaryPrivateC4 n base q₀ (host (physicalCompleteGraph n) w)< -2*u)) ≤
        (4194304*(n:ℝ)^(5/2-sharedCutEta+128*v))/u^2 +
        (ordinaryNativeAccumulatedDebit n r a base q₀+384*(n:ℝ)^(3/2-sharedCutEta+64*v))/u := by
  filter_upwards [eventually_ordinary_actual_jump_and_taylor ha ha' hv hv',
    eventually_ge_atTop (12:ℕ)] with n hSteps hn
  intro r base q₀ hq hqx u hu
  let J := ordinaryPrivateC4 n base q₀
  let T := physicalCompleteOffers n
  let G := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let guard := degreeGateStrongPrefix n r a
  let c := ordinaryNativeNegativeDebit n base q₀
  let b := ordinaryNativeTaylorCost n v
  let j := ordinaryNativeBracketCost n v
  have hB (i : ℕ) :
      0≤b i := by unfold b ordinaryNativeTaylorCost sharedBFLD; positivity
  have hJ (i : ℕ) :
      0≤j i := by unfold j ordinaryNativeBracketCost sharedBFLD; positivity
  have hC (i : ℕ) (S : Graph) : 0≤c i S := le_max_left _ _
  have hD (i : ℕ) (S : Graph) :
      -c i S≤ordinaryLiveMean T (fun _ W t=>ordinaryPrivateLinearJump n base q₀ W t) i S := by
    unfold c ordinaryNativeNegativeDebit
    linarith only [le_max_right (0:ℝ)
      (-ordinaryLiveMean T (fun _ W t=>ordinaryPrivateLinearJump n base q₀ W t) i S)]
  have hT (i : ℕ) (S : Graph) (hg : guard i S) (t : Offer) (ht : t∈liveProposals T S) :
      |J (removeOffer S t)-J S-ordinaryPrivateLinearJump n base q₀ S t|≤b i :=
    (hSteps r i S hg base q₀ hq hqx t ht).1
  have hI (i : ℕ) (S : Graph) (hg : guard i S) (t : Offer) (ht : t∈liveProposals T S) :
      (J (removeOffer S t)-J S)^2≤j i := by
    have hN := (hSteps r i S hg base q₀ hq hqx t ht).2
    have hh : 0≤sharedBFLD n i := by unfold sharedBFLD; positivity
    rw [←sq_abs (J (removeOffer S t)-J S)]
    refine ((pow_le_pow_left₀ (abs_nonneg _) hN 2).trans_eq ?_)
    unfold j ordinaryNativeBracketCost
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0≤(n:ℝ)),Real.sq_sqrt hh]
    ring
  have hP := ordinary_private_actual_rank_lower_tail n r hn a ha base q₀ c hC b j hB hJ hu
    (fun i S _=>hD i S) hT hI
  dsimp only at hP
  have hG : (fun i S=>guard i S ∧ (liveProposals T S).Nonempty)=guard := by
    funext i S
    exact propext (ordinary_private_strong_live n r hn a ha i S)
  have hSum :
      (∑ i∈range H,guardedHostMean T guard (fun S=>c i S+b i) i 0 G) ≤
        ordinaryNativeAccumulatedDebit n r a base q₀+∑ i∈range H,b i := by
    unfold ordinaryNativeAccumulatedDebit
    change _ ≤ (∑ i∈range H,guardedHostMean T guard (c i) i 0 G)+_
    simp only [←sum_add_distrib,degree_gate_guarded_mean_add]
    exact sum_le_sum (fun i _=>add_le_add_right (degree_gate_guarded_mean_const_le T guard (b i) (hB i) i 0 G) _)
  have hRate := ordinary_actual_cumulative_cost n hn v
  have hP' :
      prob (actualRankLaw T) (fun z=>
        let w := acceptedTrace H (scan G (rankList z)).2
        decide (traceGood guard 0 G w ∧ J (host G w)< -2*u)) ≤
      (∑ i∈range H,j i)/u^2+
        (∑ i∈range H,guardedHostMean T (fun i S=>guard i S ∧ (liveProposals T S).Nonempty)
          (fun S=>c i S+b i) i 0 G)/u := hP
  rw [hG] at hP'
  exact hP'.trans (add_le_add (div_le_div_of_nonneg_right hRate.2 (sq_nonneg u))
    (div_le_div_of_nonneg_right (hSum.trans (add_le_add_right hRate.1 _)) hu.le))

#print axioms eventually_ordinary_fixed_center_rank_negative_debit
end
end JSP960.TrueFourCycle

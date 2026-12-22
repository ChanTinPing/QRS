module

public import TrueFourCycleSameMOrdinaryWindowRank
public import TrueFourCycleSameMOrdinaryNegativeDrift
public import TerminalDegreeLateEnergyThinPredictorTriple
@[expose] public section

/-! Source-only literal .25→.15→thin insertion. The early portion of
the original accepted transcript is kept, but no variation/debit is
charged before the chosen integer cut. -/
namespace JSP960.TrueFourCycle
open Finset Real Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.JointRankLaw
open JSP960.BookSingleSurvival.RankPermutation JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.IntegerCut
open scoped Classical Topology BigOperators
noncomputable section

def ordinaryNativeWindowDebit (n r A : ℕ) (a : ℝ) (base : Offer) (q₀ : ℝ) : ℝ :=
  ∑ i∈range (lowerCommonSteps n),guardedHostMean (physicalCompleteOffers n)
    (degreeGateStrongPrefix n r a) (fun G=>if A ≤ i then ordinaryNativeNegativeDebit n base q₀ i G else 0)
    i 0 (physicalCompleteGraph n)

def ordinaryNativePrefixPrivateBad (n r A : ℕ) (a : ℝ) (base : Offer) (q₀ s : ℝ)
    (z : ActualRank (physicalCompleteOffers n)) : Bool :=
  let G := physicalCompleteGraph n
  let w := acceptedTrace A (scan G (rankList z)).2
  decide (traceGood (degreeGateStrongPrefix n r a) 0 G w ∧ ordinaryPrivateC4 n base q₀ (host G w)< -s)

theorem ordinary_quarter_cut_le_shared (n : ℕ) (hn : 1≤n) :
    actualCut (1/4:ℝ) n≤lowerCommonSteps n :=
  degree_gate_actualCut_antitone_exponent n hn (by norm_num [sharedCutEta] : sharedCutEta≤1/4)

set_option maxHeartbeats 1000000 in
theorem eventually_ordinary_actual_window_negative_debit {a v : ℝ} (ha : 0<a)
    (ha' : a/4≤2*sharedCutEta) (hv : 0<v) (hv' : v≤canonicalBFLGamma/10000) :
    ∀ᶠ n : ℕ in atTop,∀ r A : ℕ,A≤lowerCommonSteps n →
      ∀ (base : Offer) (q₀ : ℝ),0≤q₀ → q₀*√(n:ℝ)≤4 →
      ∀ (start u : ℝ),0<u →
        prob (actualRankLaw (physicalCompleteOffers n))
          (ordinaryNativePrefixPrivateBad n r (lowerCommonSteps n) a base q₀ (start+2*u)) ≤
        prob (actualRankLaw (physicalCompleteOffers n))
          (ordinaryNativePrefixPrivateBad n r A a base q₀ start)+
        ((4194304*(n:ℝ)^(5/2-sharedCutEta+128*v))/u^2 +
          (ordinaryNativeWindowDebit n r A a base q₀+384*(n:ℝ)^(3/2-sharedCutEta+64*v))/u) := by
  filter_upwards [eventually_ordinary_actual_jump_and_taylor ha ha' hv hv',
    eventually_ge_atTop (12:ℕ)] with n hSteps hn
  intro r A hAH base q₀ hq hqx start u hu
  let J := ordinaryPrivateC4 n base q₀
  let T := physicalCompleteOffers n
  let G := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let guard := degreeGateStrongPrefix n r a
  let c := ordinaryNativeNegativeDebit n base q₀
  let b := ordinaryNativeTaylorCost n v
  let j := ordinaryNativeBracketCost n v
  have hB (i : ℕ) : 0≤b i := by unfold b ordinaryNativeTaylorCost sharedBFLD; positivity
  have hJ (i : ℕ) : 0≤j i := by unfold j ordinaryNativeBracketCost sharedBFLD; positivity
  have hC (i : ℕ) (S : Graph) : 0≤c i S := le_max_left _ _
  have hD (i : ℕ) (S : Graph) (_ : A ≤ i) (hg : guard i S) (hLive : (liveProposals T S).Nonempty) :
      -(c i S+b i)≤ordinaryLiveMean T (fun _ W t=>J (removeOffer W t)-J W) i S := by
    apply ordinary_score_drift_from_signed_and_taylor T i S (fun _ W=>J W)
      (ordinaryPrivateLinearJump n base q₀) (c i S) (b i) hLive
    · unfold c ordinaryNativeNegativeDebit
      linarith only [le_max_right (0:ℝ)
        (-ordinaryLiveMean T (fun _ W t=>ordinaryPrivateLinearJump n base q₀ W t) i S)]
    · exact fun t ht=>(hSteps r i S hg base q₀ hq hqx t ht).1
  have hI (i : ℕ) (S : Graph) (_ : A ≤ i) (hg : guard i S) (t : Offer) (ht : t∈liveProposals T S) :
      (J (removeOffer S t)-J S)^2≤j i := by
    have hN := (hSteps r i S hg base q₀ hq hqx t ht).2
    have hh : 0≤sharedBFLD n i := by unfold sharedBFLD; positivity
    rw [←sq_abs (J (removeOffer S t)-J S)]
    refine (pow_le_pow_left₀ (abs_nonneg _) hN 2).trans_eq ?_
    unfold j ordinaryNativeBracketCost
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0≤(n:ℝ)),Real.sq_sqrt hh]
    ring
  let e := (Fintype.equivFin (BookSingleSurvival.Catalog.OfferType T.toList)).symm
  have hProb := ordinary_original_rank_window_tail T guard J A H hAH G (completeInitial_nodup n)
    (fun i S=>c i S+b i) (fun i S=>add_nonneg (hC i S) (hB i)) j hJ hD hI e start hu
  dsimp only at hProb
  have hGuard : (fun i S=>guard i S ∧ (liveProposals T S).Nonempty)=guard := by
    funext i S
    exact propext (ordinary_private_strong_live n r hn a ha i S)
  rw [hGuard] at hProb
  have hBracket : (∑ i∈range H,if A ≤ i then j i else 0)≤
      4194304*(n:ℝ)^(5/2-sharedCutEta+128*v) := by
    refine (sum_le_sum (fun i (_ : i∈range H)=>?_)).trans (ordinary_actual_cumulative_cost n hn v).2
    split
    · exact le_rfl
    · exact hJ i
  have hCost : (∑ i∈range H,guardedHostMean T guard (fun S=>if A ≤ i then c i S+b i else 0) i 0 G)≤
      ordinaryNativeWindowDebit n r A a base q₀+384*(n:ℝ)^(3/2-sharedCutEta+64*v) := by
    calc
      _ ≤ ordinaryNativeWindowDebit n r A a base q₀+∑ i∈range H,b i := by
        unfold ordinaryNativeWindowDebit
        change _≤(∑ i∈range H,guardedHostMean T guard (fun S=>if A ≤ i then c i S else 0) i 0 G)+_
        rw [←sum_add_distrib]
        apply sum_le_sum
        intro i _
        by_cases hi : A ≤ i
        · simp only [ite_eq_left hi,degree_gate_guarded_mean_add]
          exact add_le_add_right (degree_gate_guarded_mean_const_le T guard (b i) (hB i) i 0 G) _
        · simp only [ite_eq_right hi]
          exact le_add_of_nonneg_right (hB i)
      _ ≤ _ := add_le_add_right (ordinary_actual_cumulative_cost n hn v).1 _
  exact hProb.trans (add_le_add_right (add_le_add (div_le_div_of_nonneg_right hBracket (sq_nonneg u))
    (div_le_div_of_nonneg_right hCost hu.le)) _)

#print axioms ordinary_quarter_cut_le_shared
#print axioms eventually_ordinary_actual_window_negative_debit
end
end JSP960.TrueFourCycle

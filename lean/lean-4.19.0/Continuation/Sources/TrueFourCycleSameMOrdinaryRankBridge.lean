module

public import TrueFourCycleSameMOrdinaryFixedCenter
public import TrueFourCycleSameMOrdinaryGrid
@[expose] public section

/-! Source-only accepted-cut wrapper. The signed predictable input is
still the grouped physical drift from the ordinary arm analysis. The
same fixed center q₀ occurs in every use of that field and score. -/
namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.JointRankLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.RankPermutation
open JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators
noncomputable section

theorem ordinary_score_drift_from_signed_and_taylor (T : Finset Offer)
    (i : ℕ) (G : Graph) (J : ℕ→Graph→ℝ) (D : Graph→Offer→ℝ)
    (a b : ℝ) (hA : (liveProposals T G).Nonempty)
    (hSign : -a ≤ ordinaryLiveMean T (fun _ S u=>D S u) i G)
    (hTaylor : ∀ u∈liveProposals T G, |J (i+1) (removeOffer G u)-J i G-D G u|≤b) :
    -(a+b) ≤ ordinaryLiveMean T (fun l S u=>J (l+1) (removeOffer S u)-J l S) i G := by
  let A := liveProposals T G
  have hC : (0:ℝ)<(A.card:ℝ) := by exact_mod_cast card_pos.mpr hA
  have hSum : (∑ u∈A,(D G u-b))≤∑ u∈A,(J (i+1) (removeOffer G u)-J i G) := by
    apply sum_le_sum
    intro u hu
    have hh := (abs_le.mp (hTaylor u hu)).1
    linarith only [hh]
  have hh := div_le_div_of_nonneg_right hSum hC.le
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _ hC.ne'] at hh
  change -a ≤ (∑ u∈A,D G u)/(A.card:ℝ) at hSign
  change -(a+b) ≤ (∑ u∈A,(J (i+1) (removeOffer G u)-J i G))/(A.card:ℝ)
  linarith only [hSign,hh]

theorem ordinary_private_strong_live (n r : ℕ) (hn : 12≤n) (a : ℝ) (ha : 0<a)
    (i : ℕ) (G : Graph) :
    (degreeGateStrongPrefix n r a i G ∧ (liveProposals (physicalCompleteOffers n) G).Nonempty) ↔
      degreeGateStrongPrefix n r a i G :=
  ⟨And.left,fun h=>⟨h,degree_gate_t4_good_nonempty n hn a ha i G h.1⟩⟩

/-- No nominal-rank substitution. The event is the ordinary private score
at the exact accepted cut of the original process, with the whole
same-path strong guard. This does not prove the signed drift premise. -/
theorem ordinary_private_actual_rank_lower_tail (n r : ℕ) (hn : 12≤n)
    (a : ℝ) (ha : 0<a) (base : Offer) (q₀ : ℝ)
    (c : ℕ→Graph→ℝ) (hc : ∀ i G,0≤c i G)
    (b j : ℕ→ℝ) (hb : ∀ i,0≤b i) (hj : ∀ i,0≤j i) {u : ℝ} (hu : 0<u) :
    let H := lowerCommonSteps n
    let T := physicalCompleteOffers n
    let G := physicalCompleteGraph n
    let active := degreeGateStrongPrefix n r a
    let J := ordinaryPrivateC4 n base q₀
    (∀ i S,active i S →
      -c i S≤ordinaryLiveMean T (fun _ W t=>ordinaryPrivateLinearJump n base q₀ W t) i S) →
    (∀ i S,active i S → ∀ t∈liveProposals T S,
      |J (removeOffer S t)-J S-ordinaryPrivateLinearJump n base q₀ S t|≤b i) →
    (∀ i S,active i S → ∀ t∈liveProposals T S,
      (J (removeOffer S t)-J S)^2≤j i) →
    prob (actualRankLaw T) (fun x=>
      let w := acceptedTrace H (scan G (rankList x)).2
      decide (traceGood active 0 G w ∧
        J (host G w)< -2*u)) ≤
      (∑ i∈Finset.range H,j i)/u^2 +
      (∑ i∈Finset.range H,guardedHostMean T
        (fun i S=>active i S ∧ (liveProposals T S).Nonempty) (fun S=>c i S+b i) i 0 G)/u := by
  intro H T G active J hC hTaylor hJump
  let e := (Fintype.equivFin (OfferType T.toList)).symm
  have hStart : 0≤J G := ordinary_private_complete_initial_nonneg n (by omega) base q₀
  have hActive : (fun i S=>active i S ∧ (liveProposals T S).Nonempty)=active := by
    funext i S
    exact propext (ordinary_private_strong_live n r hn a ha i S)
  have hProb := ordinary_actual_stopped_rank_lower_tail T active (fun _ S=>J S)
    (fun i S=>c i S+b i) H G (completeInitial_nodup n) hStart
    (fun i S=>add_nonneg (hc i S) (hb i)) j hj
    (fun i S hS hLive=>ordinary_score_drift_from_signed_and_taylor T i S (fun _ W=>J W)
      (ordinaryPrivateLinearJump n base q₀) (c i S) (b i) hLive (hC i S hS) (hTaylor i S hS))
    hJump e hu
  rw [hActive] at hProb ⊢
  exact hProb

#print axioms ordinary_score_drift_from_signed_and_taylor
#print axioms ordinary_private_actual_rank_lower_tail
#print axioms ordinary_private_strong_live
end
end JSP960.TrueFourCycle

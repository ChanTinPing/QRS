module

public import TrueFourCycleSameMOrdinaryThickAbsoluteCompensator
@[expose] public section

/-! Source only. Two orientations of the original stopped window use
the same absolute signed compensator and the same Taylor and bracket estimates. -/
namespace JSP960.TrueFourCycle
open Finset Real Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.JointRankLaw
open JSP960.BookSingleSurvival.RankPermutation JSP960.CodegreeMomentAssembly
open scoped Classical Topology BigOperators
noncomputable section

def ordinaryNativeAbsoluteWindowCompensator (n r A K : ℕ) (a : ℝ) (base : Offer) (q₀ : ℝ) : ℝ :=
  ∑ i∈Ico A K,ordinaryNativeGuardedAbsoluteDrift n r a base q₀ i

def ordinaryNativeSignedPrefixPrivateBad (n r K : ℕ) (a : ℝ) (base : Offer)
    (q₀ orientation s : ℝ) (z : ActualRank (physicalCompleteOffers n)) : Bool :=
  let G := physicalCompleteGraph n
  let w := acceptedTrace K (scan G (rankList z)).2
  decide (traceGood (degreeGateStrongPrefix n r a) 0 G w ∧
    orientation*ordinaryPrivateC4 n base q₀ (host G w)< -s)

def ordinaryNativePrefixPrivateAbsoluteBad (n r K : ℕ) (a : ℝ) (base : Offer)
    (q₀ s : ℝ) (z : ActualRank (physicalCompleteOffers n)) : Bool :=
  let G := physicalCompleteGraph n
  let w := acceptedTrace K (scan G (rankList z)).2
  decide (traceGood (degreeGateStrongPrefix n r a) 0 G w ∧
    s< |ordinaryPrivateC4 n base q₀ (host G w)|)

private theorem ordinary_native_guarded_abs_window_eq_range
    (n r A K : ℕ) (a : ℝ) (base : Offer) (q₀ : ℝ) :
    (∑ i∈range K,guardedHostMean (physicalCompleteOffers n) (degreeGateStrongPrefix n r a)
      (fun G=>if A≤ i then |ordinaryNativeSignedLinearDrift n base q₀ i G| else 0)
      i 0 (physicalCompleteGraph n))=
        ordinaryNativeAbsoluteWindowCompensator n r A K a base q₀ := by
  have hPoint (i : ℕ) :
      guardedHostMean (physicalCompleteOffers n) (degreeGateStrongPrefix n r a)
        (fun G=>if A≤ i then |ordinaryNativeSignedLinearDrift n base q₀ i G| else 0)
        i 0 (physicalCompleteGraph n) =
      if A≤ i then ordinaryNativeGuardedAbsoluteDrift n r a base q₀ i else 0 := by
    by_cases hi : A≤ i
    · simp only [ite_eq_left hi,ordinaryNativeGuardedAbsoluteDrift]
    · simp only [ite_eq_right hi,ordinary_guarded_zero_score]
  unfold ordinaryNativeAbsoluteWindowCompensator
  simp_rw [hPoint]
  rw [←Finset.sum_filter]
  apply sum_congr _ (fun _ _=>rfl)
  ext i
  simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico,and_comm]

private theorem ordinary_live_mean_smul (T : Finset Offer) (i : ℕ) (G : Graph)
    (f : ℕ→Graph→Offer→ℝ) (s : ℝ) :
    ordinaryLiveMean T (fun j S t=>s*f j S t) i G=s*ordinaryLiveMean T f i G := by
  unfold ordinaryLiveMean
  rw [←mul_sum,mul_div_assoc]

set_option maxHeartbeats 1000000 in
theorem eventually_ordinary_actual_window_signed_of_absolute_compensator {a v : ℝ}
    (ha : 0<a) (ha' : a/4≤2*sharedCutEta) (hv : 0<v) (hv' : v≤canonicalBFLGamma/10000) :
    ∀ᶠ n : ℕ in atTop,∀ r A K : ℕ,A≤K → K≤lowerCommonSteps n →
      ∀ (base : Offer) (q₀ : ℝ),0≤q₀ → q₀*√(n:ℝ)≤4 →
      ∀ (s start u : ℝ),|s|=1 → 0<u →
        prob (actualRankLaw (physicalCompleteOffers n))
          (ordinaryNativeSignedPrefixPrivateBad n r K a base q₀ s (start+2*u)) ≤
        prob (actualRankLaw (physicalCompleteOffers n))
          (ordinaryNativeSignedPrefixPrivateBad n r A a base q₀ s start)+
        ((4194304*(n:ℝ)^(5/2-sharedCutEta+128*v))/u^2+
          (ordinaryNativeAbsoluteWindowCompensator n r A K a base q₀+
            384*(n:ℝ)^(3/2-sharedCutEta+64*v))/u) := by
  filter_upwards [eventually_ordinary_actual_jump_and_taylor ha ha' hv hv',
    eventually_ge_atTop (12:ℕ)] with n hSteps hn
  intro r A K hAK hKH base q₀ hq hqx s start u hs hu
  let J := ordinaryPrivateC4 n base q₀
  let Js (S : Graph) := s*J S
  let F := ordinaryPrivateLinearJump n base q₀
  let T := physicalCompleteOffers n
  let G := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let guard := degreeGateStrongPrefix n r a
  let c (i : ℕ) (S : Graph) := |ordinaryNativeSignedLinearDrift n base q₀ i S|
  let b := ordinaryNativeTaylorCost n v
  let j := ordinaryNativeBracketCost n v
  have hB (i : ℕ) : 0≤b i := by unfold b ordinaryNativeTaylorCost sharedBFLD; positivity
  have hJ (i : ℕ) : 0≤j i := by unfold j ordinaryNativeBracketCost sharedBFLD; positivity
  have hC (i : ℕ) (S : Graph) : 0≤c i S := abs_nonneg _
  have hD (i : ℕ) (S : Graph) (_ : A≤ i) (hg : guard i S) (hLive : (liveProposals T S).Nonempty) :
      -(c i S+b i)≤ordinaryLiveMean T (fun _ W t=>Js (removeOffer W t)-Js W) i S := by
    apply ordinary_score_drift_from_signed_and_taylor T i S (fun _ W=>Js W)
      (fun W t=>s*F W t) (c i S) (b i) hLive
    · rw [ordinary_live_mean_smul]
      change -|ordinaryNativeSignedLinearDrift n base q₀ i S|≤
        s*ordinaryNativeSignedLinearDrift n base q₀ i S
      simpa only [abs_mul,hs,one_mul] using
        neg_abs_le (s*ordinaryNativeSignedLinearDrift n base q₀ i S)
    · intro t ht
      have H := (hSteps r i S hg base q₀ hq hqx t ht).1
      change |J (removeOffer S t)-J S-F S t|≤b i at H
      change |s*J (removeOffer S t)-s*J S-s*F S t|≤b i
      rw [show s*J (removeOffer S t)-s*J S-s*F S t=s*(J (removeOffer S t)-J S-F S t) by ring,
        abs_mul,hs,one_mul]
      exact H
  have hI (i : ℕ) (S : Graph) (_ : A≤ i) (hg : guard i S) (t : Offer) (ht : t∈liveProposals T S) :
      (Js (removeOffer S t)-Js S)^2≤j i := by
    have hN := (hSteps r i S hg base q₀ hq hqx t ht).2
    have hh : 0≤sharedBFLD n i := by unfold sharedBFLD; positivity
    have hss : s^2=1 := by rw [←sq_abs s,hs,one_pow]
    change (s*J (removeOffer S t)-s*J S)^2≤j i
    rw [←mul_sub,mul_pow,hss,one_mul,←sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hN 2).trans_eq ?_
    unfold j ordinaryNativeBracketCost
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0≤(n:ℝ)),Real.sq_sqrt hh]
    ring
  let e := (Fintype.equivFin (BookSingleSurvival.Catalog.OfferType T.toList)).symm
  have hProb := ordinary_original_rank_window_tail T guard Js A K hAK G (completeInitial_nodup n)
    (fun i S=>c i S+b i) (fun i S=>add_nonneg (hC i S) (hB i)) j hJ hD hI e start hu
  dsimp only at hProb
  have hGuard : (fun i S=>guard i S ∧ (liveProposals T S).Nonempty)=guard := by
    funext i S
    exact propext (ordinary_private_strong_live n r hn a ha i S)
  rw [hGuard] at hProb
  have hBracket : (∑ i∈range K,if A≤ i then j i else 0)≤
      4194304*(n:ℝ)^(5/2-sharedCutEta+128*v) := by
    refine le_trans (b:=∑ i∈range K,j i) ?_ ?_
    · apply sum_le_sum
      intro i _
      split
      · exact le_rfl
      · exact hJ i
    · exact (sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hKH) (fun i _ _=>hJ i)).trans
        (ordinary_actual_cumulative_cost n hn v).2
  have hCost :
      (∑ i∈range K,guardedHostMean T guard (fun S=>if A≤ i then c i S+b i else 0) i 0 G)≤
        ordinaryNativeAbsoluteWindowCompensator n r A K a base q₀+
          384*(n:ℝ)^(3/2-sharedCutEta+64*v) := by
    calc
      _ ≤ ordinaryNativeAbsoluteWindowCompensator n r A K a base q₀+∑ i∈range K,b i := by
        rw [←ordinary_native_guarded_abs_window_eq_range n r A K a base q₀,←sum_add_distrib]
        apply sum_le_sum
        intro i _
        change guardedHostMean T guard (fun S=>if A≤ i then c i S+b i else 0) i 0 G≤
          guardedHostMean T guard (fun S=>if A≤ i then c i S else 0) i 0 G+b i
        by_cases hi : A≤ i
        · simp only [ite_eq_left hi,degree_gate_guarded_mean_add]
          exact add_le_add_right (degree_gate_guarded_mean_const_le T guard (b i) (hB i) i 0 G) _
        · simp only [ite_eq_right hi]
          exact le_add_of_nonneg_right (hB i)
      _ ≤ _ := add_le_add_right
        ((sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hKH) (fun i _ _=>hB i)).trans
          (ordinary_actual_cumulative_cost n hn v).1) _
  exact hProb.trans (add_le_add_right (add_le_add (div_le_div_of_nonneg_right hBracket (sq_nonneg u))
    (div_le_div_of_nonneg_right hCost hu.le)) _)


theorem ordinary_thick_absolute_window_compensator_tendsto {a v : ℝ}
    (ha : 0<a) (ha' : a/4≤2*sharedCutEta) (hv : 0<v)
    (hv' : v≤canonicalBFLGamma/10000) (r : ℕ) (base : Offer) :
    Tendsto (fun n=>ordinaryNativeAbsoluteWindowCompensator n r (actualCut (1/4:ℝ) n)
      (ordinaryQuarterJoin n) a base (ordinaryNominalCenter n)/(n:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  simpa only [ordinaryNativeAbsoluteWindowCompensator,ordinaryThickBand] using
    ordinary_actual_thick_absolute_compensator_tendsto ha ha' hv hv' r base

/-- The chosen absolute signed compensator can be used at either
absolute-tail endpoint, with a single exact accepted prefix law. -/
theorem eventually_ordinary_actual_window_absolute_tail {a v : ℝ}
    (ha : 0<a) (ha' : a/4≤2*sharedCutEta) (hv : 0<v) (hv' : v≤canonicalBFLGamma/10000) :
    ∀ᶠ n : ℕ in atTop,∀ r A K : ℕ,A≤K → K≤lowerCommonSteps n →
      ∀ (base : Offer) (q₀ : ℝ),0≤q₀ → q₀*√(n:ℝ)≤4 →
      ∀ (start u : ℝ),0<u →
        prob (actualRankLaw (physicalCompleteOffers n))
          (ordinaryNativePrefixPrivateAbsoluteBad n r K a base q₀ (start+2*u)) ≤
        2*prob (actualRankLaw (physicalCompleteOffers n))
          (ordinaryNativePrefixPrivateAbsoluteBad n r A a base q₀ start)+
        2*((4194304*(n:ℝ)^(5/2-sharedCutEta+128*v))/u^2+
          (ordinaryNativeAbsoluteWindowCompensator n r A K a base q₀+
            384*(n:ℝ)^(3/2-sharedCutEta+64*v))/u) := by
  filter_upwards [eventually_ordinary_actual_window_signed_of_absolute_compensator ha ha' hv hv']
    with n hWindow
  intro r A K hAK hKH base q₀ hq hqx start u hu
  let T := physicalCompleteOffers n
  let G := physicalCompleteGraph n
  let Q := actualRankLaw T
  have hStart (s : ℝ) (hs : |s|=1) :
      prob Q (ordinaryNativeSignedPrefixPrivateBad n r A a base q₀ s start) ≤
        prob Q (ordinaryNativePrefixPrivateAbsoluteBad n r A a base q₀ start) := by
    apply prob_mono_on
    intro z _ hz
    let w := acceptedTrace A (scan G (rankList z)).2
    let x := ordinaryPrivateC4 n base q₀ (host G w)
    have h : traceGood (degreeGateStrongPrefix n r a) 0 G w ∧ s*x< -start :=
      of_decide_eq_true hz
    have hb : -|x|≤s*x := by simpa only [abs_mul,hs,one_mul] using neg_abs_le (s*x)
    exact decide_eq_true ⟨h.1,show start< |x| by linarith only [hb,h.2]⟩
  have hEnd :
      prob Q (ordinaryNativePrefixPrivateAbsoluteBad n r K a base q₀ (start+2*u))≤
        prob Q (ordinaryNativeSignedPrefixPrivateBad n r K a base q₀ 1 (start+2*u))+
        prob Q (ordinaryNativeSignedPrefixPrivateBad n r K a base q₀ (-1) (start+2*u)) := by
    apply ordinary_finite_prob_union_of_imp
    intro z hz
    let w := acceptedTrace K (scan G (rankList z)).2
    let x := ordinaryPrivateC4 n base q₀ (host G w)
    have h : traceGood (degreeGateStrongPrefix n r a) 0 G w ∧ start+2*u< |x| :=
      of_decide_eq_true hz
    by_cases hx : 0≤x
    · have h' : (-1:ℝ)*x< -(start+2*u) := by
        rw [abs_of_nonneg hx] at h
        linarith only [h.2]
      exact Or.inr (decide_eq_true ⟨h.1,h'⟩)
    · have h' : (1:ℝ)*x< -(start+2*u) := by
        rw [abs_of_neg (lt_of_not_ge hx)] at h
        linarith only [h.2]
      exact Or.inl (decide_eq_true ⟨h.1,h'⟩)
  have hPos := hWindow r A K hAK hKH base q₀ hq hqx 1 start u (by norm_num) hu
  have hNeg := hWindow r A K hAK hKH base q₀ hq hqx (-1) start u (by norm_num) hu
  exact hEnd.trans ((add_le_add hPos hNeg).trans (by
    linarith only [hStart 1 (by norm_num),hStart (-1) (by norm_num)]))

#print axioms eventually_ordinary_actual_window_absolute_tail

#print axioms eventually_ordinary_actual_window_signed_of_absolute_compensator
end
end JSP960.TrueFourCycle

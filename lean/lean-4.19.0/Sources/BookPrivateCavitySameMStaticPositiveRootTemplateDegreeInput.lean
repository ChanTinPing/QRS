module

public import BookPrivateCavitySameMStaticPositiveRootTemplateQuotient
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CodegreeMomentAssembly JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.JointRankLaw JSP960.BookSingleSurvival.PrefixMixture
open Catalog WitnessMass OffPathEnvelope FirstMoment PrefixExpectation AnnealFixed GlobalRankLaw RankPermutation
open SpreadFromGuard IntegerCut PairScore PreparedCalibration PriorCompetition PathLayout Replay Eager DepthReady FuelChoice
open scoped ENNReal BigOperators Topology Classical
noncomputable section

theorem t4_traceGood_extract_endpoint (good : ℕ→Graph→Prop) {H : ℕ}
    (i : ℕ) (g : Graph) (w : PrefixTrace H) (h : traceGood good i g w) :
    good (i+H) (host g w) := by
  induction H generalizing i g with
  | zero => exact h
  | succ H ih =>
    have hT := (show good i g ∧ w.1.isSome ∧ traceGood good (i+1) (advance g w.1) w.2 from h).2.2
    have hh := ih (i+1) (advance g w.1) w.2 hT
    change good (i+(H+1)) (host (advance g w.1) w.2)
    rwa [show i+(H+1)=i+1+H by omega]

theorem t4_cut_degree_uniform (n : ℕ) (a : ℝ) (G : Graph)
    (h : t4ActualGood n a (lowerCommonSteps n) G) :
    ∀ v<n,|(degree G v:ℝ)-(n:ℝ)*t4CutP n|<
      (2*(n:ℝ)^(-canonicalBFLError))*((n:ℝ)*t4CutP n) := by
  intro v hv
  apply lt_of_not_ge
  intro hc
  have hh : sharedBFLH n=lowerCommonSteps n := rfl
  have hp : sharedBFLp n (lowerCommonSteps n)=t4CutP n := rfl
  apply h.1.2.2
  exact ⟨v,mem_range.mpr hv,hh.ge,by simpa only [hp] using hc⟩

theorem t4_actual_cut_calibrated_live_catalogue {a : ℝ} (ha : 0<a)
    (haη : a≤2*sharedCutEta) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : Graph), t4ActualGood n a (lowerCommonSteps n) G →
    let T := physicalCompleteOffers n
    let os := suffixCatalog T G
    let hw := suffixCatalog_eligible T G
    let D := lowerCommonD n
    let ε := 3*(n:ℝ)^(-a/4)
    let B := ⌊2*D⌋₊
    ∀ (Root : Type u) [Fintype Root] [DecidableEq Root] [Nonempty Root] (e : Root→CutEdge G) (d : ℕ),0<d →
      (∀ e : CutEdge G,((physicalCatalog G os.toFinset hw).offers e).card≤B) ∧
      ∃ fuel : ℕ,
        Fintype.card (OfferType os)≤fuel+1 ∧ d≤fuel+1 ∧
        (∀ X : Layout Root os fuel,
          (X.stem++X.left).length≤d → (X.stem++X.right).length≤d →
          ∀ get : Address Root G os fuel→ℝ,
          pathConditions get (fuel+1) (rootCall X.r {e X.r}) 1 (X.stem++X.left) →
          pathConditions get (fuel+1) (rootCall X.s {e X.s}) 1 (X.stem++X.right) →
          SiteCalibrated X (fun r=>{e r}) D (fuel+1)) ∧
        let Q := benchmark D 1
        let mass := ∏ tag : Root,(callMass (rootCall (L:=fuel) (os:=os) tag {e tag}) (fuel+1) 1).toReal
        (1-ε)^(Fintype.card Root)*Q^(Fintype.card Root)≤mass ∧ mass≤(1+ε)^(Fintype.card Root)*Q^(Fintype.card Root) := by
  classical
  have ha' : a≤2*(1/10000000000:ℝ) := haη
  filter_upwards [t4_actual_cut_local_cavity ha ha'] with n hc
  intro G hG
  dsimp only
  intro Root iF iD iN e d hd
  let T := physicalCompleteOffers n
  let os := suffixCatalog T G
  let hw := suffixCatalog_eligible T G
  let D := lowerCommonD n
  obtain ⟨⟨_,hq,hRow⟩,_⟩ := hG.1
  obtain ⟨_,_,hGeo⟩ := complete_accepted_geometry hq
  have hPool (t : Offer) (ht : Eligible G t) : t∈os.toFinset := by
    have htT : t∈T := physicalCompleteStateOK_pool hq ht
    have hh : t∈liveProposals T G := Finset.mem_filter.mpr ⟨htT,ht⟩
    simpa [os,suffixCatalog] using hh
  have hSort (e : Edge) (he : e∈G.toFinset) : e.1<e.2 := (hGeo e (List.mem_toFinset.mp he)).1
  have hBound (e : Edge) (he : e∈G.toFinset) : e.2<n := (hGeo e (List.mem_toFinset.mp he)).2
  have hNE : os.toFinset = liveProposals T G := by simp [os,suffixCatalog]
  have hW : wheelGuard n (lowerCommonSteps n) (2^(33+1)-3) (n.choose 2:ℝ)
      ((n:ℝ)^(-a/4)) (lowerCommonSteps n) G := by
    right
    intro u j hj
    exact (hG.2.resolve_left (lt_irrefl _)) u j
      (hj.trans (by norm_num [sharedWheelOrder]))
  have hRow' (w : Edge) (hw' : w∈G.toFinset) :
      |((edgeHitChoices os.toFinset w).card:ℝ)-D|≤(n:ℝ)^(-a)*D := by
    dsimp [D]
    rw [hNE,lowerCommonD_matches_wheelDensity,←lowerCommonM₀_matches_completeMass]
    exact hRow w hw'
  exact hc G os hw hPool hSort hBound
    (by simpa only [←lowerCommonD_matches_wheelDensity] using! hRow') hW Root e d hd

def t4DegreePrefixInputBad (K : ℕ) (a σ : ℝ) (n : ℕ)
    (r : ActualRank (physicalCompleteOffers n)) : Bool :=
  t4ClassicalBit (¬t4ActualGood n a (lowerCommonSteps n) (t4ActualPrefixHost n r) ∨
    t4RootedBoundedSizeBad K σ n (t4ActualPrefixHost n r))

attribute [local irreducible] actualRankLaw physicalCompleteOffers physicalCompleteGraph t4ActualPrefixHost

theorem t4_degree_prefix_input_bad_small {a : ℝ} (ha : 0<a) (ha' : a<canonicalBFLGamma)
    (K : ℕ) (q σ : ℝ) (hq : 0≤q) (hσ : 0<σ) :
    ∀ᶠ n : ℕ in atTop,
      prob (actualRankLaw (physicalCompleteOffers n)) (t4DegreePrefixInputBad K a σ n)≤(n:ℝ)^(-q) := by
  filter_upwards [t4_rooted_all_bounded_templates ha ha' K (q+1) σ (by linarith) hσ,
    t4_eventually_cut_gate ha ha' (q+1) (by linarith),
    eventually_ge_atTop (6:ℕ)] with n hS hG hN
  let D := actualRankLaw (physicalCompleteOffers n)
  let A : ActualRank (physicalCompleteOffers n)→Bool := fun r=>!actualRankGate
    (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n) (t4ActualGood n a) r
  let B : ActualRank (physicalCompleteOffers n)→Bool := fun r=>t4ClassicalBit
    (t4RootedBoundedSizeBad K σ n (t4ActualPrefixHost n r))
  have hA : prob D A≤5*(n:ℝ)^(-(q+1)) := hG
  have hB : prob D B≤(n:ℝ)^(-(q+1)) := hS
  have hM : prob D (t4DegreePrefixInputBad K a σ n)≤prob D (fun r=>A r || B r) := by
    apply prob_mono_on
    intro r _ hr
    rcases (t4ClassicalBit_iff _).mp hr with h|h
    · have hTrace : ¬traceGood (t4ActualGood n a) 0 (physicalCompleteGraph n)
          (t4ActualPrefixTrace n r) := by
        intro ht
        apply h
        unfold t4ActualPrefixHost
        simpa only [zero_add] using t4_traceGood_extract_endpoint _ 0 _ _ ht
      have hGate : A r=true := by
        unfold A
        rw [show actualRankGate (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
          (t4ActualGood n a) r=false from decide_eq_false hTrace]
        rfl
      simp [hGate]
    · have hSize : B r=true := (t4ClassicalBit_iff _).mpr h
      simp [hSize]
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  calc
    _ ≤ prob D (fun r=>A r || B r) := hM
    _ ≤ prob D A+prob D B := finite_prob_or_bound D A B
    _ ≤ 5*(n:ℝ)^(-(q+1))+(n:ℝ)^(-(q+1)) := add_le_add hA hB
    _ = 6*(n:ℝ)^(-(q+1)) := by ring
    _ ≤ (n:ℝ)*(n:ℝ)^(-(q+1)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (Real.rpow_nonneg hn0.le _)
    _ = _ := by
      nth_rw 1 [←Real.rpow_one (n:ℝ)]
      rw [←Real.rpow_add hn0]
      congr 1
      ring

theorem t4_degree_prefix_gate_extract {K n : ℕ} {a σ : ℝ}
    {r : ActualRank (physicalCompleteOffers n)}
    (h : t4DegreePrefixInputBad K a σ n r=false) :
    t4ActualGood n a (lowerCommonSteps n) (t4ActualPrefixHost n r) ∧
    ¬t4RootedBoundedSizeBad K σ n (t4ActualPrefixHost n r) := by
  have hn (h' : ¬t4ActualGood n a (lowerCommonSteps n) (t4ActualPrefixHost n r) ∨
      t4RootedBoundedSizeBad K σ n (t4ActualPrefixHost n r)) : False := by
    have he : t4DegreePrefixInputBad K a σ n r=true := (t4ClassicalBit_iff _).mpr h'
    simp [h] at he
  exact ⟨by_contra fun h' => hn (Or.inl h'),fun h'=>hn (Or.inr h')⟩

end
end JSP960.BookPrivateCavity.SameM

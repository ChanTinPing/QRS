module

public import TerminalDegreeNativeFinite
public import TerminalDegreeActualPrefixMixture
public import TerminalDegreeNativeNumerics
@[expose] public section

/-! Discharge the finite physical-catalogue premises at the genuine
accepted common cutoff, then discard prefix information in the final law. -/
namespace JSP960.TerminalDegreeAdaptive
open Filter Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition SeedAndAncestors PrefixMixture
open PreparedWitness PreparedCalibration PathLayout Replay IntegerCut
open GlobalRankLaw RankPermutation Timeline JSP960.CodegreeMomentAssembly
open scoped Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def nativeTerminalDegreeBad (N : ℕ) (lo hi : ℝ) (g : Graph) : Bool :=
  t4ClassicalBit (∃ u : Fin N, (degree g u.val:ℝ)≤lo ∨ hi≤(degree g u.val:ℝ))

def nativeDegreeCutGood (N : ℕ) (a σ : ℝ) (K : ℕ) (G : Graph) : Bool :=
  t4ClassicalBit (t4ActualGood N a (lowerCommonSteps N) G ∧ ¬t4RootedBoundedSizeBad K σ N G)

theorem degree_outcome_probability_same {E : Type*} [Fintype E] [DecidableEq E]
    (p : GridRank E→Prop) :
    prob (rankOutcomeLaw (Fintype.equivFin E).symm) (fun w=>t4ClassicalBit (p w)) =
      probability (uniformFinite (GridRank E)) p := by
  classical
  let e := (Fintype.equivFin E).symm
  let F := Equiv.equivCongr (Equiv.refl (Fin (Fintype.card E))) e.symm
  have hCard : Fintype.card (GridRank E)=(Fintype.card E).factorial := by
    rw [Fintype.card_congr F,Fintype.card_perm,Fintype.card_fin]
  unfold prob probability
  dsimp only [rankOutcomeLaw,uniformFinite]
  rw [←hCard]
  refine sum_congr (by ext w; simp only [mem_univ]) ?_
  intro w _
  by_cases h : p w <;> simp [t4ClassicalBit,h,bit]

theorem native_degree_actual_prefix_bad
    (N K : ℕ) (a σ ε : ℝ)
    (h : prob (actualRankLaw (physicalCompleteOffers N)) (t4DegreePrefixInputBad K a σ N)≤ε) :
    prob (prefixLaw (physicalCompleteOffers N) (lowerCommonSteps N) (physicalCompleteGraph N))
      (fun w=> !(nativeDegreeCutGood N a σ K (host (physicalCompleteGraph N) w)))≤ε := by
  classical
  let T := physicalCompleteOffers N
  let g := physicalCompleteGraph N
  let H := lowerCommonSteps N
  let f (w : PrefixTrace H) := !(nativeDegreeCutGood N a σ K (host g w))
  have hRank := rank_accepted_prefix_probability T H g (completeInitial_nodup N) f
  change prob (prefixLaw T H g) f≤_
  rw [←hRank]
  refine (prob_mono_on _ _ _ (fun r _ hr=>?_)).trans h
  apply (t4ClassicalBit_iff _).mpr
  change ¬t4ActualGood N a H (t4ActualPrefixHost N r) ∨ t4RootedBoundedSizeBad K σ N (t4ActualPrefixHost N r)
  by_contra hn
  push Not at hn
  have ht : nativeDegreeCutGood N a σ K (t4ActualPrefixHost N r)=true :=
    (t4ClassicalBit_iff _).mpr hn
  change (!(nativeDegreeCutGood N a σ K (t4ActualPrefixHost N r)))=true at hr
  simp [ht] at hr

theorem native_degree_actual_suffix_event
    (N : ℕ) (G : Graph) (hg : G.Nodup) (hSort : Canonical G) (hGeo : ∀ e∈G,e.2<N)
    (q δ lo hi ε : ℝ)
    (hLo : ∀ u : Fin N, lo≤(1-3*δ)*q*(degree G u.val:ℝ))
    (hHi : ∀ u : Fin N, (1+3*δ)*q*(degree G u.val:ℝ)≤hi)
    (h : let E := OfferType (suffixCatalog (physicalCompleteOffers N) G)
      probability (uniformFinite (GridRank E))
        (fun e=>degreeRatioBad (degreePhysicalGraph N G)
          (degreePhysicalGraph N (suffixTerminal (physicalCompleteOffers N) G e)) q δ)≤ε) :
    prob (suffixLaw (physicalCompleteOffers N) G)
      (fun e=>nativeTerminalDegreeBad N lo hi (suffixTerminal (physicalCompleteOffers N) G e))≤ε := by
  classical
  let T := physicalCompleteOffers N
  let p (e : SuffixRanks T G) :=
    degreeRatioBad (degreePhysicalGraph N G) (degreePhysicalGraph N (suffixTerminal T G e)) q δ
  have hF : ∀ e : SuffixRanks T G,
      nativeTerminalDegreeBad N lo hi (suffixTerminal T G e)=true→t4ClassicalBit (p e)=true := by
    intro e he
    obtain ⟨u,hu⟩ := (t4ClassicalBit_iff _).mp he
    apply (t4ClassicalBit_iff _).mpr
    use u
    let W := List.ofFn (fun i=>(e i).1)
    change ((degreeSite (degreePhysicalGraph N (scan G W).1) u).card:ℝ)≤
      (1-3*δ)*q*((degreeSite (degreePhysicalGraph N G) u).card:ℝ) ∨
      (1+3*δ)*q*((degreeSite (degreePhysicalGraph N G) u).card:ℝ)≤
        (degreeSite (degreePhysicalGraph N (scan G W).1) u).card
    rw [degree_physical_row_exact G hg hSort hGeo u,
      degree_physical_row_exact (scan G W).1 (scan_nodup W G hg)
        (fun z hz=>hSort z (mem_of_mem_scan W G hz)) (fun z hz=>hGeo z (mem_of_mem_scan W G hz)) u]
    exact hu.imp (fun h0=>h0.trans (hLo u)) (fun h1=>(hHi u).trans h1)
  refine (prob_mono_on _ _ (fun e=>t4ClassicalBit (p e)) (fun e _ he=>hF e he)).trans ?_
  rw [suffixLaw,degree_outcome_probability_same]
  exact h

#print axioms native_degree_actual_prefix_bad
#print axioms native_degree_actual_suffix_event
end
end JSP960.TerminalDegreeAdaptive

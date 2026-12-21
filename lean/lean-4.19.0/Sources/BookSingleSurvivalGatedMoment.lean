module

public import BookSingleSurvivalFirstMoment
@[expose] public section

/-! # The lower book moment on the same prefix gate as the pair upper -/
namespace JSP960.BookSingleSurvival.GatedMoment
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival JSP960.CodegreeDistinctOverlap
open PrefixExpectation PrefixCompletion PrefixMixture SeedAndAncestors MarkedReplay MarkedCover FirstMoment
open scoped BigOperators
set_option maxHeartbeats 1000000
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem prefixValue_eq_gate_mean (T : Finset Offer) (good : ℕ → Graph → Prop)
    (f : Graph → ℝ) (h i : ℕ) (g : Graph) :
    prefixValue T good (fun G => mean (suffixLaw T G) (fun w => f (suffixTerminal T G w))) h i g =
      mean (mixedLaw T h g) (fun x => if traceGood good i g x.1
        then f (suffixTerminal T (host g x.1) x.2) else 0) := by
  rw [prefixValue_eq_mixed_expectation,mixedLaw,compound_mean (prefixLaw T h g)
    (fun w => suffixLaw T (host g w))
    (fun w r => if traceGood good i g w then f (suffixTerminal T (host g w) r) else 0)]
  apply Finset.sum_congr rfl
  intro w _
  simp only
  congr 1
  by_cases hw : traceGood good i g w
  · simp [hw]
  · simp [hw,mean]

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem actual_mixed_gated_first_moment
    (T : Finset Offer) (good : ℕ → Graph → Prop) (steps i : ℕ) (g : Graph)
    (u v : ℕ) (huv : u ≠ v) (tip : J → ℕ) (inj : Function.Injective tip)
    (away : ∀ j, tip j ≠ u ∧ tip j ≠ v)
    (k d n B K N : ℕ) (hk : 2 ≤ k) (hJ : Fintype.card J ≤ n)
    (Cap D p S R a : ℝ)
    (hCap : 0 ≤ Cap) (hD : 0 < D) (hp : 0 ≤ p) (hS : 0 ≤ S) (hR : 0 ≤ R) (ha : 0 ≤ a)
    (hDcal : D = (n:ℝ)*p^2) (hB : (B:ℝ) ≤ (K:ℝ)*D) (hTail : longBudget D K d ≤ p)
    (hPow : ∀ m ∈ ({1,2} : Finset ℕ), Cap^(k-m) ≤ R*D^(k-m))
    (hV : ∀ G, good (i+steps) G → ((availableTips u v tip G).card:ℝ) ≤ Cap)
    (hN : ∀ G, good (i+steps) G → N ≤ (availableTips u v tip G).card)
    (hSpread : ∀ F : Finset Edge, F.card ≤ 6*d+5 →
      guardedSeedSurvival T F good steps i g ≤ S*p^F.card)
    (hLocal : ∀ G, good (i+steps) G → ∀ C ∈ (availableTips u v tip G).powersetCard k,
      ∀ hB : ∀ r : Tags {j // j ∈ C},
        watchedEdge u v (fun j : {j // j ∈ C} => tip j.1) r ∈ G.toFinset,
      Nonempty (LocalBookInput T G u v (fun j : {j // j ∈ C} => tip j.1) hB d n B D a)) :
    a * (((N.choose k:ℕ):ℝ) * guardedSeedSurvival T ∅ good steps i g -
        (D^k/(k.factorial:ℝ)) * (8*R*baseBudget D*S*p*(k:ℝ)^2)) ≤
      mean (mixedLaw T steps g) (fun x =>
        if traceGood good i g x.1 then anchoredTerminalCount u v tip k
          (suffixTerminal T (host g x.1) x.2) else 0) := by
  classical
  let U := anchoredPopulation u v tip k
  let V (G : Graph) := completedRisk u v huv tip inj away k G d n B D
  have hU := lower_population_from_guard T good steps i g u v tip k N hN
  have hSpos : 0 ≤ baseBudget D := by
    have h := OffPathEnvelope.scale_pos hD.le
    unfold baseBudget
    positivity
  have hV' := (completed_risk_prefix u v huv tip inj away k d n B K T good steps i g
      Cap D p S hCap hD hp hS hDcal hB hTail hV hSpread).trans
      (completed_book_budget (J:=J) n k hk hJ D Cap p S (baseBudget D) R hD.le hCap hp hS
        hSpos hR hDcal hPow)
  have hsub := mul_le_mul_of_nonneg_left (sub_le_sub hU hV') ha
  change _ ≤ a*(prefixValue T good U steps i g-prefixValue T good V steps i g) at hsub
  rw [←prefix_sub,←prefix_const_mul] at hsub
  refine hsub.trans ((prefix_mono_good T good _ _ steps i g (fun G hg => ?_)).trans
    ((prefixValue_eq_gate_mean T good (anchoredTerminalCount u v tip k) steps i g).le))
  exact suffix_first_lower T G u v huv tip inj away k d n B D a hD ha (hLocal G hg)


/-- The unqueried-tip subtype is in exact bijection with the permitted
finite sets of ambient tips. Both count each unordered book once. -/
theorem anchoredCount_eq_book_fiber (U A : Finset ℕ) (u v k : ℕ)
    (hA : A = {u,v}) (G : Graph) :
    anchoredTerminalCount u v (fun x : {x // x ∈ U \ A} => x.1) k G =
      ∑ C ∈ (U \ A).powersetCard k,
        bit (bookPresent (fun x y => edge x y ∈ G) (⟨A,C⟩ : Book ℕ)) := by
  let E : {x // x ∈ U \ A} ↪ ℕ := Function.Embedding.subtype _
  have hMap : Finset.univ.map E = U \ A := by
    ext x
    simp only [Finset.mem_map,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨y,rfl⟩
      exact y.2
    · exact fun h => ⟨⟨x,h⟩,rfl⟩
  have hSet : (U \ A).powersetCard k = ((Finset.univ : Finset {x // x ∈ U \ A}).powersetCard k).map
      (Finset.mapEmbedding E).toEmbedding := by
    conv_lhs => rw [←hMap,Finset.powersetCard_map]
  rw [hSet,Finset.sum_map]
  unfold anchoredTerminalCount score fullBookFamily
  apply Finset.sum_congr rfl
  intro C _
  congr 1
  apply Bool.eq_iff_iff.mpr
  change bookHit u v (fun x => x.1) G C = true ↔
    bookPresent (fun x y => edge x y ∈ G) (⟨A,C.map E⟩ : Book ℕ) = true
  rw [bookHit_eq_terminalTest,RealRankBridge.terminalTest_spec]
  simp only [bookPresent,decide_eq_true_eq]
  constructor
  · intro hh x hx y hy
    have hx' : x = u ∨ x = v := by simpa [hA] using hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
    rcases hx' with rfl|rfl
    · exact hh (true,⟨j,hj⟩)
    · exact hh (false,⟨j,hj⟩)
  · intro hh z
    have hy : z.2.1.1 ∈ C.map E := Finset.mem_map.mpr ⟨z.2.1,z.2.2,rfl⟩
    have hu : u ∈ A := by simp [hA]
    have hv : v ∈ A := by simp [hA]
    cases hz : z.1
    · simpa [watchedEdge,hz] using hh v hv _ hy
    · simpa [watchedEdge,hz] using hh u hu _ hy

/-- Sum the gated lower first moments over unordered anchors. The
same fixed graph projection and same accepted-prefix gate are
shared with every two-book query. -/
theorem all_anchor_first_lower {W : Type*} (P : OutcomeLaw W)
    (G : W → Graph) (gate : W → Bool) (U : Finset ℕ) (k : ℕ) (L : ℝ)
    (hL : ∀ A ∈ U.powersetCard 2, ∀ u v : ℕ, u ≠ v → A = {u,v} →
      L ≤ mean P (fun w => if gate w then
        anchoredTerminalCount u v (fun x : {x // x ∈ U \ A} => x.1) k (G w) else 0)) :
    (U.card.choose 2:ℝ)*L ≤ first P (allSecondBooks U k)
      (gateHit gate (fun w => bookPresent (fun x y => edge x y ∈ G w))) := by
  classical
  let f (A : Finset ℕ) (w : W) :=
    ∑ C ∈ (U \ A).powersetCard k,
      bit (gateHit gate (fun w => bookPresent (fun x y => edge x y ∈ G w)) w (⟨A,C⟩ : Book ℕ))
  have hA (A : Finset ℕ) (hA : A ∈ U.powersetCard 2) : L ≤ mean P (f A) := by
    obtain ⟨u,v,huv,he⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hA).2
    refine (hL A hA u v huv he).trans_eq ?_
    apply Finset.sum_congr rfl
    intro w _
    have hh := anchoredCount_eq_book_fiber U A u v k he (G w)
    by_cases hg : gate w = true
    · simp only [hg,ite_true,f,gateHit,Bool.true_and,hh]
    · have hgg : gate w = false := Bool.eq_false_iff.mpr hg
      simp [hgg,f,gateHit,bit]
  calc
    _ = ∑ _ ∈ U.powersetCard 2, L := by simp [Finset.card_powersetCard,nsmul_eq_mul]
    _ ≤ ∑ A ∈ U.powersetCard 2, mean P (f A) := Finset.sum_le_sum hA
    _ = _ := by
      unfold mean first score
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      rw [←Finset.mul_sum]
      congr 1
      rw [allSecondBooks,Finset.sum_sigma]

/-- A separately verified aggregate lower replaces the pointwise
single-book field of RelativeBookSurvival. Its other two fields
remain precisely the separated and overlapping two-book conditions. -/
theorem hit_from_aggregated_lower {W : Type*} {V : Type} [DecidableEq V]
    (P : OutcomeLaw W) (U : Finset V) (k : ℕ) (hit : W → Book V → Bool)
    (p sep mult a lam L : ℝ) (hp : 0 < p) (hs : 0 ≤ sep) (hm : 0 ≤ mult)
    (ha : 1 ≤ a) (hq : p⁻¹ ≤ a * Real.sqrt U.card)
    (hk : 2 ≤ k) (hn : 2*(k+1) ≤ U.card)
    (hSparse : a*(2*(k:ℝ))^2 ≤ Real.sqrt U.card)
    (hlam : (U.card:ℝ)*p^2 ≤ lam)
    (hL₀ : 0 ≤ L) (hL : L ≤ first P (allSecondBooks U k) hit)
    (hSep : ∀ b ∈ allSecondBooks U k, ∀ c ∈ allSecondBooks U k,
      overlapSize b.1 b.2 c = 0 → prob P (fun w => hit w b && hit w c) ≤ (1+sep)*p^(4*k))
    (hOverlap : ∀ b ∈ allSecondBooks U k, ∀ c ∈ allSecondBooks U k,
      0 < overlapSize b.1 b.2 c → prob P (fun w => hit w b && hit w c) ≤ mult*p^(4*k-sharedEdges b.1 b.2 c)) :
    L^2 ≤ hitProb P (allSecondBooks U k) hit *
      ((1+sep+mult*distinctCost U.card k a)*(mass U.card k p)^2 +
        mult*mass U.card k p * Real.exp (2*Real.sqrt (lam*k))) := by
  have hRel : RelativeBookSurvival P U k hit p 1 sep mult := by
    refine ⟨?_,hSep,hOverlap⟩
    intro b _
    simp only [sub_self,zero_mul]
    unfold prob
    exact Finset.sum_nonneg (fun _ h => mul_nonneg (P.weight_nonneg _ h) (by unfold bit; split <;> norm_num))
  have hUpper := (book_moments_from_relative_survival P U k hit hp hs hm ha hq hk hn hSparse hlam hRel).2
  exact (pow_le_pow_left₀ hL₀ hL _).trans ((second_moment_hit P _ hit).trans
    (mul_le_mul_of_nonneg_left hUpper (hitProb_mem_Icc P _ hit).1))


abbrev MixedOutcome (T : Finset Offer) (steps : ℕ) (g : Graph) :=
  Σ w : PrefixTrace steps, SuffixRanks T (host g w)

def mixedGraph (T : Finset Offer) (steps : ℕ) (g : Graph)
    (x : MixedOutcome T steps g) : Graph := suffixTerminal T (host g x.1) x.2

def mixedGood (T : Finset Offer) (steps i : ℕ) (g : Graph)
    (good : ℕ → Graph → Prop) (x : MixedOutcome T steps g) : Bool :=
  decide (traceGood good i g x.1)

def mixedUngatedHit (T : Finset Offer) (steps : ℕ) (g : Graph)
    (x : MixedOutcome T steps g) (b : Book ℕ) : Bool :=
  bookPresent (fun u v => edge u v ∈ mixedGraph T steps g x) b

def mixedGatedHit (T : Finset Offer) (steps i : ℕ) (g : Graph)
    (good : ℕ → Graph → Prop) : MixedOutcome T steps g → Book ℕ → Bool :=
  gateHit (mixedGood T steps i g good) (mixedUngatedHit T steps g)

/-- On any true common guard on which the prefix codegree pool and
cavity hypotheses hold, this is the actual aggregate first moment
of the graph threshold family used by the two-book method. -/
theorem mixed_aggregate_first
    (T : Finset Offer) (good : ℕ → Graph → Prop) (steps i : ℕ) (g : Graph)
    (U : Finset ℕ) (k d n B K N : ℕ) (hk : 2 ≤ k) (hUn : U.card ≤ n)
    (Cap D p S R a : ℝ)
    (hCap : 0 ≤ Cap) (hD : 0 < D) (hp : 0 ≤ p) (hS : 0 ≤ S) (hR : 0 ≤ R) (ha : 0 ≤ a)
    (hDcal : D = (n:ℝ)*p^2) (hB : (B:ℝ) ≤ (K:ℝ)*D) (hTail : longBudget D K d ≤ p)
    (hPow : ∀ m ∈ ({1,2} : Finset ℕ), Cap^(k-m) ≤ R*D^(k-m))
    (hSpread : ∀ F : Finset Edge, F.card ≤ 6*d+5 →
      guardedSeedSurvival T F good steps i g ≤ S*p^F.card)
    (hInput : ∀ A ∈ U.powersetCard 2, ∀ u v : ℕ, u ≠ v → A = {u,v} →
      ∀ G, good (i+steps) G →
      let tip : {x // x ∈ U \ A} → ℕ := Subtype.val
      let V := availableTips u v tip G
      (V.card:ℝ) ≤ Cap ∧ N ≤ V.card ∧
      ∀ C ∈ V.powersetCard k, ∀ hBook : ∀ r : Tags {j // j ∈ C},
        watchedEdge u v (fun j : {j // j ∈ C} => tip j.1) r ∈ G.toFinset,
          Nonempty (LocalBookInput T G u v (fun j : {j // j ∈ C} => tip j.1) hBook d n B D a)) :
    (U.card.choose 2:ℝ)*(a * (((N.choose k:ℕ):ℝ) * guardedSeedSurvival T ∅ good steps i g -
        (D^k/(k.factorial:ℝ)) * (8*R*baseBudget D*S*p*(k:ℝ)^2))) ≤
      first (mixedLaw T steps g) (allSecondBooks U k) (mixedGatedHit T steps i g good) := by
  classical
  apply all_anchor_first_lower (mixedLaw T steps g) (mixedGraph T steps g) (mixedGood T steps i g good)
  intro A hA u v huv he
  let tip : {x // x ∈ U \ A} → ℕ := Subtype.val
  have hTip (x : {x // x ∈ U \ A}) : tip x ≠ u ∧ tip x ≠ v := by
    have hh := (Finset.mem_sdiff.mp x.2).2
    constructor
    · intro hu
      change x.1 = u at hu
      exact hh (by simp [he,hu])
    · intro hv
      change x.1 = v at hv
      exact hh (by simp [he,hv])
  have hJ : Fintype.card {x // x ∈ U \ A} ≤ n := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_card Finset.sdiff_subset).trans hUn
  simpa only [mixedGood,mixedGraph,decide_eq_true_eq] using
    actual_mixed_gated_first_moment T good steps i g u v huv tip Subtype.val_injective hTip
      k d n B K N hk hJ Cap D p S R a hCap hD hp hS hR ha hDcal hB hTail hPow
      (fun G hG => (hInput A hA u v huv he G hG).1)
      (fun G hG => (hInput A hA u v huv he G hG).2.1)
      hSpread (fun G hG => (hInput A hA u v huv he G hG).2.2)


/-- The cutoff pool in the first-moment input is the exact ordinary
codegree, including cases where the anchor edge is already absent. -/
theorem cutoff_pool_card_eq_common_neighbors (U A : Finset ℕ)
    (u v : ℕ) (he : A = {u,v}) (G : Graph) :
    (availableTips u v (fun x : {x // x ∈ U \ A} => x.1) G).card =
      (commonNeighbors U A (fun x y => edge x y ∈ G)).card := by
  classical
  let E : {x // x ∈ U \ A} ↪ ℕ := Function.Embedding.subtype _
  have hh : (availableTips u v (fun x : {x // x ∈ U \ A} => x.1) G).map E =
      commonNeighbors U A (fun x y => edge x y ∈ G) := by
    ext y
    simp only [Finset.mem_map,commonNeighbors,Finset.mem_filter]
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hM := Finset.mem_sdiff.mp x.2
      have hF := (Finset.mem_filter.mp hx).2
      refine ⟨hM.1,hM.2,?_⟩
      intro j hj
      have hh : j = u ∨ j = v := by simpa [he] using hj
      change edge j x.val ∈ G
      rcases hh with rfl|rfl <;> exact List.mem_toFinset.mp (hF (by simp [tipSpokes]))
    · rintro ⟨hU,hA,hE⟩
      refine ⟨⟨y,Finset.mem_sdiff.mpr ⟨hU,hA⟩⟩,?_,rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      intro e he'
      simp only [tipSpokes,Finset.mem_insert,Finset.mem_singleton] at he'
      rcases he' with rfl|rfl
      · exact List.mem_toFinset.mpr (hE u (by simp [he]))
      · exact List.mem_toFinset.mpr (hE v (by simp [he]))
  rw [←hh,Finset.card_map]

theorem actual_max_codegree_lower_with_aggregate
    (T : Finset Offer) (good : ℕ → Graph → Prop) (steps i : ℕ) (g : Graph)
    (U : Finset ℕ) (k : ℕ) (p sep mult a lam L : ℝ)
    (hp : 0 < p) (hs : 0 ≤ sep) (hm : 0 ≤ mult)
    (ha : 1 ≤ a) (hq : p⁻¹ ≤ a * Real.sqrt U.card)
    (hk : 2 ≤ k) (hn : 2*(k+1) ≤ U.card)
    (hSparse : a*(2*(k:ℝ))^2 ≤ Real.sqrt U.card)
    (hlam : (U.card:ℝ)*p^2 ≤ lam) (hL₀ : 0 ≤ L)
    (hL : L ≤ first (mixedLaw T steps g) (allSecondBooks U k) (mixedGatedHit T steps i g good))
    (hSep : ∀ b ∈ allSecondBooks U k, ∀ c ∈ allSecondBooks U k,
      overlapSize b.1 b.2 c = 0 →
        prob (mixedLaw T steps g) (fun w => mixedGatedHit T steps i g good w b &&
          mixedGatedHit T steps i g good w c) ≤ (1+sep)*p^(4*k))
    (hOverlap : ∀ b ∈ allSecondBooks U k, ∀ c ∈ allSecondBooks U k,
      0 < overlapSize b.1 b.2 c →
        prob (mixedLaw T steps g) (fun w => mixedGatedHit T steps i g good w b &&
          mixedGatedHit T steps i g good w c) ≤ mult*p^(4*k-sharedEdges b.1 b.2 c)) :
    L^2 ≤ (∑ w ∈ (mixedLaw T steps g).outcomes,
        if ∃ A ∈ U.powersetCard 2, k ≤ (commonNeighbors U A
          (fun x y => edge x y ∈ mixedGraph T steps g w)).card
        then (mixedLaw T steps g).weight w else 0) *
      ((1+sep+mult*distinctCost U.card k a)*(mass U.card k p)^2 +
        mult*mass U.card k p * Real.exp (2*Real.sqrt (lam*k))) := by
  classical
  rw [←hitProb_eq_graph_threshold (mixedLaw T steps g) U k
    (fun w x y => edge x y ∈ mixedGraph T steps g w)]
  refine (hit_from_aggregated_lower (mixedLaw T steps g) U k (mixedGatedHit T steps i g good)
    p sep mult a lam L hp hs hm ha hq hk hn hSparse hlam hL₀ hL hSep hOverlap).trans ?_
  apply mul_le_mul_of_nonneg_right
  · exact gated_hitProb_le (mixedLaw T steps g) (allSecondBooks U k)
      (mixedGood T steps i g good) (mixedUngatedHit T steps g)
  · unfold distinctCost mass
    positivity


end
end JSP960.BookSingleSurvival.GatedMoment


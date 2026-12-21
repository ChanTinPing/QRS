module

public import BookSingleSurvivalPrefixMixture
public import BookSingleSurvivalPrivacyMass
@[expose] public section

/-! # A genuine single-book first moment through the deletion prefix -/
namespace JSP960.BookSingleSurvival.FirstMoment
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.CodegreeMomentAssembly JSP960.BookJointSurvival JSP960.BookPrivateCavity
open MeasureTheory
open PrefixExpectation PrefixCompletion PrefixMixture SeedAndAncestors MarkedReplay MarkedCover
open Catalog Replay Eager PriorCompetition PreparedCalibration PathLayout ConcreteBlocks ContinuousConditioning FirstKeep PrivacyMass
open scoped BigOperators ENNReal
set_option maxHeartbeats 1000000
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

variable {J : Type*} [Fintype J] [DecidableEq J]

def bookHit (u v : ℕ) (tip : J → ℕ) (G : Graph) (C : Finset J) : Bool :=
  decide (markedSeed u v tip C ⊆ G.toFinset)

omit [Fintype J] [DecidableEq J] in
theorem bookHit_eq_terminalTest
    (u v : ℕ) (tip : J → ℕ) (G : Graph) (C : Finset J) :
    bookHit u v tip G C = RealRankBridge.terminalTest u v (fun j : {j // j ∈ C} => tip j.1) G := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [RealRankBridge.terminalTest_spec]
  simp only [bookHit,markedSeed]
  constructor
  · intro h r
    apply List.mem_toFinset.mp
    apply (of_decide_eq_true h)
    exact Finset.mem_biUnion.mpr ⟨r.2.1,r.2.2,by cases hr : r.1 <;> simp [tipSpokes,watchedEdge,hr]⟩
  · intro h
    apply decide_eq_true
    intro e he
    obtain ⟨j,hj,he⟩ := Finset.mem_biUnion.mp he
    simp only [tipSpokes,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl
    · exact List.mem_toFinset.mpr (h (true,⟨j,hj⟩))
    · exact List.mem_toFinset.mpr (h (false,⟨j,hj⟩))

def fullBookFamily (J : Type*) [Fintype J] [DecidableEq J] (k : ℕ) : Finset (Finset J) :=
  (Finset.univ : Finset J).powersetCard k

def anchoredTerminalCount (u v : ℕ) (tip : J → ℕ) (k : ℕ) (G : Graph) : ℝ :=
  score (fullBookFamily J k) (fun G C => bookHit u v tip G C) G

theorem anchored_count_nonneg (u v : ℕ) (tip : J → ℕ) (k : ℕ) (G : Graph) :
    0 ≤ anchoredTerminalCount u v tip k G := by
  unfold anchoredTerminalCount score
  exact Finset.sum_nonneg (fun _ _ => by unfold bit; split <;> norm_num)

theorem suffix_probability_nonneg (T : Finset Offer) (G : Graph) (q : SuffixRanks T G → Bool) :
    0 ≤ prob (suffixLaw T G) q := by
  unfold prob
  exact Finset.sum_nonneg (fun _ h => mul_nonneg ((suffixLaw T G).weight_nonneg _ h)
    (by unfold bit; split <;> norm_num))

/-- Explicit fixed-host hypotheses of the one-book result. The private
probability is the IID full tape, not an independent model for the
true accepted graph. The common host proof may supply the same bounds
for all books. -/
structure LocalBookInput
    (T : Finset Offer) (G : Graph) {I : Type*} [Fintype I] [DecidableEq I]
    (u v : ℕ) (tip : I → ℕ) (hBook : ∀ r, watchedEdge u v tip r ∈ G.toFinset)
    (d n B : ℕ) (D a : ℝ) where
  L : ℕ
  fuel : ℕ
  goodNodup : G.Nodup
  fuelCap : fuel ≤ L
  fuelLong : Fintype.card (OfferType (suffixCatalog T G)) ≤ fuel+1
  depthCap : d ≤ L+1
  labels : ∀ O ∈ suffixCatalog T G, ∀ x ∈ faceVerts O, x < n
  calibrate : ∀ (hw : ∀ O ∈ (suffixCatalog T G).toFinset, Eligible G O)
    (e : HostEdge G), ((physicalCatalog G (suffixCatalog T G).toFinset hw).offers e).card ≤ B
  sites : ∀ X : Layout (Tags I) (suffixCatalog T G) L,
    (X.stem++X.left).length ≤ d → (X.stem++X.right).length ≤ d →
    ∀ get : Address (Tags I) G (suffixCatalog T G) L → ℝ,
    pathConditions get (fuel+1) (rootCall X.r (realRootFocus u v tip hBook X.r)) 1 (X.stem++X.left) →
    pathConditions get (fuel+1) (rootCall X.s (realRootFocus u v tip hBook X.s)) 1 (X.stem++X.right) →
    SiteCalibrated X (realRootFocus u v tip hBook) D (fuel+1)
  keep : ∀ j : Owner (Tags I) (suffixCatalog T G),
    ENNReal.ofReal ((3:ℝ)/4) ≤ law (g:=G) (L:=L) j
      (blockKeep allTags (realRootFocus u v tip hBook) fuel 1 j)
  privateLower : a ≤ ((Measure.pi (fun _ : Address (Tags I) G (suffixCatalog T G) L => clockMeasure))
    {get | ((book (fun o => catalog (nextCall o)) (fuel+1)
      (rootInput allTags (realRootFocus u v tip hBook) 1)).run get).2 = true}).toReal

theorem suffixCatalog_eligible (T : Finset Offer) (G : Graph)
    (O : Offer) (h : O ∈ (suffixCatalog T G).toFinset) : Eligible G O := by
  have h' : O ∈ liveProposals T G := by simpa [suffixCatalog] using h
  exact (Finset.mem_filter.mp h').2

/-- Apply the genuine ranked one-book coupling with the independently
calibrated lower mass, even if a rare host has a risk bound larger
than one. No inequality is multiplied by a negative error factor. -/
theorem actual_one_book_from_calibration
    (T : Finset Offer) (G : Graph)
    (u v : ℕ) (huv : u ≠ v) (tip : J → ℕ) (inj : Function.Injective tip)
    (away : ∀ j, tip j ≠ u ∧ tip j ≠ v)
    (hBook : ∀ r, watchedEdge u v tip r ∈ G.toFinset)
    (d n B : ℕ) (D a : ℝ) (hD : 0 < D) (ha : 0 ≤ a)
    (W : LocalBookInput T G u v tip hBook d n B D a) :
    a*(1 - ∑ x : OrderedMarks J, PairScore.markedRisk u v huv tip inj away x.1 x.2 G d n B D) ≤
    prob (suffixLaw T G) (fun w => RealRankBridge.terminalTest u v tip (suffixTerminal T G w)) := by
  classical
  let e := (Fintype.equivFin (OfferType (suffixCatalog T G))).symm
  have hw : ∀ O ∈ (suffixCatalog T G).toFinset, Eligible G O := suffixCatalog_eligible T G
  have h := PairScore.actual_terminal_with_marked_risk (L:=W.L) u v huv tip inj away hBook
    W.goodNodup e W.fuel d n B W.fuelCap W.fuelLong W.depthCap hw hD W.labels
    (W.calibrate hw) W.sites W.keep
  let I := ((Measure.pi (fun j : Owner (Tags J) (suffixCatalog T G) => law (g:=G) (L:=W.L) j))
    (allKeep (blockKeep allTags (realRootFocus u v tip hBook) W.fuel 1))).toReal
  let A := ∑ x : OrderedMarks J, PairScore.markedRisk u v huv tip inj away x.1 x.2 G d n B D
  let q := prob (suffixLaw T G) (fun w => RealRankBridge.terminalTest u v tip (suffixTerminal T G w))
  change a*(1-A) ≤ q
  have h' : I*(1-A) ≤ q := by
    unfold A
    rw [Fintype.sum_prod_type]
    exact h
  have hI : a ≤ I := by
    unfold I
    rw [block_mass_eq_private_book allTags (realRootFocus u v tip hBook) W.fuel W.fuelCap 1]
    exact W.privateLower
  by_cases hA : A ≤ 1
  · exact (mul_le_mul_of_nonneg_right hI (sub_nonneg.mpr hA)).trans h'
  · have h0 : 0 ≤ q := suffix_probability_nonneg _ _ _
    exact (mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr (le_of_lt (lt_of_not_ge hA)))).trans h0

def anchoredPopulation (u v : ℕ) (tip : J → ℕ) (k : ℕ) (G : Graph) : ℝ :=
  (((availableTips u v tip G).card).choose k : ℝ)

theorem bookWatchedPresent (u v : ℕ) (tip : J → ℕ) (G : Graph) (C : Finset J)
    (hC : C ⊆ availableTips u v tip G) :
    ∀ r : Tags {j // j ∈ C},
      watchedEdge u v (fun j : {j // j ∈ C} => tip j.1) r ∈ G.toFinset := by
  have hSeed := (available_iff_seed u v tip C G).mp hC
  have hit : bookHit u v tip G C = true := by simp [bookHit,hSeed]
  rw [bookHit_eq_terminalTest,RealRankBridge.terminalTest_spec] at hit
  exact fun r => List.mem_toFinset.mpr (hit r)

theorem suffix_first_lower
    (T : Finset Offer) (G : Graph)
    (u v : ℕ) (huv : u ≠ v) (tip : J → ℕ) (inj : Function.Injective tip)
    (away : ∀ j, tip j ≠ u ∧ tip j ≠ v)
    (k d n B : ℕ) (D a : ℝ) (hD : 0 < D) (ha : 0 ≤ a)
    (hLocal : ∀ C ∈ (availableTips u v tip G).powersetCard k,
      ∀ hB : ∀ r : Tags {j // j ∈ C},
        watchedEdge u v (fun j : {j // j ∈ C} => tip j.1) r ∈ G.toFinset,
      Nonempty (LocalBookInput T G u v (fun j : {j // j ∈ C} => tip j.1) hB d n B D a)) :
    a*(anchoredPopulation u v tip k G - completedRisk u v huv tip inj away k G d n B D) ≤
      mean (suffixLaw T G) (fun w => anchoredTerminalCount u v tip k (suffixTerminal T G w)) := by
  classical
  let V := (availableTips u v tip G).powersetCard k
  let Q (C : Finset J) := prob (suffixLaw T G) (fun w => bookHit u v tip (suffixTerminal T G w) C)
  let A (C : Finset J) := ∑ x : OrderedMarks {j // j ∈ C},
        PairScore.markedRisk u v huv (fun j : {j // j ∈ C} => tip j.1)
          (inj.comp Subtype.val_injective) (fun j => away j.1) x.1 x.2 G d n B D
  have hC (C : Finset J) (hc : C ∈ V) : a*(1-A C) ≤ Q C := by
    let hB := bookWatchedPresent u v tip G C (Finset.mem_powersetCard.mp hc).1
    let W := Classical.choice (hLocal C hc hB)
    unfold Q A
    simp only [bookHit_eq_terminalTest]
    exact actual_one_book_from_calibration T G u v huv (fun j : {j // j ∈ C} => tip j.1)
      (inj.comp Subtype.val_injective) (fun j => away j.1) hB d n B D a hD ha W
  calc
    _ = ∑ C ∈ V, a*(1-A C) := by
      simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
      unfold V anchoredPopulation completedRisk A
      rw [Finset.card_powersetCard]
    _ ≤ ∑ C ∈ V, Q C := Finset.sum_le_sum hC
    _ ≤ ∑ C ∈ fullBookFamily J k, Q C := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro C hc
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp hc).2⟩
      · intro C _ _
        exact suffix_probability_nonneg _ _ _
    _ = _ := (first_eq_query_sum (suffixLaw T G) (fullBookFamily J k) _).symm

theorem prefix_sub (T : Finset Offer) (good : ℕ → Graph → Prop)
    (q w : Graph → ℝ) (steps i : ℕ) (g : Graph) :
    prefixValue T good (fun G => q G - w G) steps i g =
      prefixValue T good q steps i g - prefixValue T good w steps i g := by
  simp only [sub_eq_add_neg]
  rw [prefix_add]
  congr 1
  simpa only [neg_one_mul] using prefix_const_mul T good (-1) w steps i g

theorem lower_population_from_guard
    (T : Finset Offer) (good : ℕ → Graph → Prop) (steps i : ℕ) (g : Graph)
    (u v : ℕ) (tip : J → ℕ) (k N : ℕ)
    (hC : ∀ G, good (i+steps) G → N ≤ (availableTips u v tip G).card) :
    ((N.choose k:ℕ):ℝ)*guardedSeedSurvival T ∅ good steps i g ≤
      prefixValue T good (anchoredPopulation u v tip k) steps i g := by
  rw [←prefix_pay]
  apply prefix_mono_good
  intro G hG
  have hh : ∀ e ∈ (∅ : Finset Edge), e ∈ G := by simp
  rw [pay,ite_eq_left hh]
  unfold anchoredPopulation
  exact_mod_cast Nat.choose_le_choose k (hC G hG)

/-- Finite lower first moment with the actual unconditioned prefix/restart
law. The only uninstantiated asymptotic inputs are a *common* good prefix
with a supplied survival/pool mass, and the stated local cavity controls.
In particular the loss is not postulated on the entire or on each book. -/
theorem actual_mixed_first_moment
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
        anchoredTerminalCount u v tip k (suffixTerminal T (host g x.1) x.2)) := by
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
    (mixed_expectation_ge_guards T good _ (anchored_count_nonneg u v tip k) steps i g))
  exact suffix_first_lower T G u v huv tip inj away k d n B D a hD ha (hLocal G hg)


end
end JSP960.BookSingleSurvival.FirstMoment


module

public import ActualThinPathAxiomAudit
public import JSP960EndpointNormalization
public import UniformDeletionLaw

@[expose] public section

namespace Palomar.TriangleWhole

open scoped BigOperators Classical Topology
open Filter Finset JSP960.TerminalInvariants JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.HistoryExpectation JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity.SameM

noncomputable section

/-- Terminal adjacency is membership of the sorted pair of labels in the edge list. -/
def terminalAdjacency {V : Type*} {N : ℕ} (e : V ≃ Fin N) (g : Graph) (u v : V) : Bool :=
  g.contains (JSP960.BookJointSurvival.edge (e u).val (e v).val)

/-- The number of present off-diagonal unordered pairs, with its finite range. -/
def edgeCount {V : Type*} [Fintype V] [DecidableEq V] (G : NativeStaticCarrier V) :
    Fin (Fintype.card (Sym2 (V ⊕ Bool)) + 1) :=
  ⟨(Reservoir.allFullHost G.1 G.2.1).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩

/-- Exactly the edge counts realized by at least one graph in the comparison class. -/
def feasibleSizes (V : Type*) [Fintype V] [DecidableEq V] :
    Finset (Fin (Fintype.card (Sym2 (V ⊕ Bool)) + 1)) :=
  (univ : Finset (NativeStaticCarrier V)).image edgeCount

def edgeCountIndex (V : Type*) [Fintype V] [DecidableEq V]
    (G : NativeStaticCarrier V) : ↥(feasibleSizes V) :=
  ⟨edgeCount G, mem_image_of_mem _ (mem_univ G)⟩

/-- Probability of an individual labelled graph in literal successive uniform deletion. -/
def deletionMass (V : Type*) [Fintype V] [DecidableEq V] (G : NativeStaticCarrier V) : ℝ :=
  let n := Fintype.card V + 2
  greedyMean (physicalCompleteOffers n)
    (fun g => bit (decide (terminalAdjacency (staticCarrierRelabel V) g = G.val)))
    (n.choose 2) (physicalCompleteGraph n)

/-- Number of edges divided by the number of possible edges. -/
def edgeDensity {V : Type*} [Fintype V] [DecidableEq V] (G : NativeStaticCarrier V) : ℝ :=
  ((edgeCount G).val : ℝ) / ((Fintype.card (V ⊕ Bool)).choose 2 : ℝ)

/-- The observed-density centered signed four-cycle sum divided by
`3 * (n.choose 4) * q^5`. An ordered cycle has eight representations.
Lean's division makes the ratio zero when the normalizer vanishes. -/
def centeredC4Ratio {V : Type*} [Fintype V] [DecidableEq V] (G : NativeStaticCarrier V) : ℝ :=
  let q := edgeDensity G
  let A := fun u v => (if G.val u v then (1 : ℝ) else 0) - q
  ((∑ a, ∑ b, ∑ c, ∑ d,
    if distinctCycle a b c d then A a b * A b c * A c d * A d a else 0) / (Nat.cast 8 : ℝ)) /
    ((Nat.cast 3 : ℝ) * ((Fintype.card (V ⊕ Bool)).choose 4 : ℝ) * q ^ 5)

/-- Total variation on a finite space, computed from its atom masses. -/
def totalVariation {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ :=
  (∑ x, |p x - q x|) / (Nat.cast 2 : ℝ)

/-- The uniform law on each fiber uses the exact edge count of the graph tested. -/
def fiber (V : Type*) [Fintype V] [DecidableEq V]
    (m : ↥(feasibleSizes V)) : Finset (NativeStaticCarrier V) :=
  univ.filter fun G => edgeCountIndex V G = m

def edgeCountMass (V : Type*) [Fintype V] [DecidableEq V]
    (m : ↥(feasibleSizes V)) : ℝ :=
  ∑ G ∈ fiber V m, deletionMass V G

/-- Draw an edge count according to the supplied weights, then draw
uniformly from the corresponding fiber. -/
def mixtureMass (V : Type*) [Fintype V] [DecidableEq V]
    (w : ↥(feasibleSizes V) → ℝ) (G : NativeStaticCarrier V) : ℝ :=
  w (edgeCountIndex V G) / (fiber V (edgeCountIndex V G)).card

/-- Conditional total variation between successive uniform deletion at size
`m` and the uniform law on the same fiber. Only sizes of positive deletion
probability contribute to probabilities under the observed edge count. -/
def conditionalDistance (V : Type*) [Fintype V] [DecidableEq V]
    (m : ↥(feasibleSizes V)) : ℝ :=
  (∑ G ∈ fiber V m, |deletionMass V G / edgeCountMass V m -
    (1 : ℝ) / (fiber V m).card|) / (Nat.cast 2 : ℝ)

end

end Palomar.TriangleWhole

namespace Palomar.TriangleWhole

open scoped BigOperators Classical Topology
open Filter Finset JSP960.TerminalInvariants JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookSingleSurvival.HistoryExpectation JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.TrueFourCycle

noncomputable section

private theorem deletionMass_eq_actual (V : Type*) [Fintype V] [DecidableEq V]
    (G : NativeStaticCarrier V) :
    deletionMass V G = actualPhysicalStaticMass V G := by
  classical
  have hAdj (g : Graph) : terminalAdjacency (staticCarrierRelabel V) g =
      finiteTerminalGraphBool (staticCarrierRelabel V) g := by
    funext u v
    apply Bool.eq_iff_iff.mpr
    simp only [terminalAdjacency, finiteTerminalGraphBool, List.contains_iff_mem, decide_eq_true_eq]
  unfold deletionMass
  simp_rw [hAdj]
  rw [← actualPhysicalStaticLaw_eq_uniformDeletion V (fun A => decide (A = G.val))]
  rw [actualPhysicalStaticLaw_prob]
  unfold weightedTest
  simp only [decide_eq_true_eq]
  rw [Finset.sum_eq_single G]
  · exact ite_eq_left rfl
  · intro H _ hHG
    exact ite_eq_right fun h => hHG (Subtype.ext h)
  · intro h
    exact (h (mem_univ _)).elim

private theorem centered_four_cycle_tail_eq (V : Type*) [Fintype V] [DecidableEq V]
    (ε : ℝ) :
    (∑ G ∈ univ.filter (fun G : NativeStaticCarrier V => ε ≤ |centeredC4Ratio G - 8 / 3|),
      deletionMass V G) = uniformDeletionC4ErrorProbability ε (Fintype.card V + 2) := by
  classical
  have hRatio (G : NativeStaticCarrier V) :
      centeredC4Ratio G = physicalCenteredC4Ratio G.val :=
    (physicalCenteredC4Ratio_eq_manuscript G).symm
  simp_rw [deletionMass_eq_actual, hRatio]
  rw [Finset.sum_filter]
  refine Eq.trans (b := weightedTest (actualPhysicalStaticMass V)
    (fun G => decide (ε ≤ |physicalCenteredC4Ratio G.val - 8 / 3|))) ?_ ?_
  · simp only [weightedTest, decide_eq_true_eq]
  rw [uniformDeletion_C4_error_probability_eq_rank]
  unfold actualPhysicalStaticMass actualStaticRankPush
  rw [weightedTest_pushforward_finite, t4_weightedTest_fullWeight]
  change prob (t4RankN (Fintype.card V + 2)) _ = prob (t4RankN (Fintype.card V + 2)) _
  congr 1
  funext r
  unfold nativeRankC4Error
  rw [physical_rank_carrier_C4_ratio]

private theorem matched_atom_eq (V : Type*) [Fintype V] [DecidableEq V]
    (G : NativeStaticCarrier V) :
    mixtureMass V (edgeCountMass V) G = fullWeight (actualSameMCandidateLaw V) G := by
  classical
  simp only [fullWeight, actualSameMCandidateLaw, mem_univ, ite_true]
  rw [← nativeStatic_matchedWeight V (actualPhysicalStaticMass V) G]
  simp only [mixtureMass, edgeCountMass, deletionMass_eq_actual, JSP960.FiberMixture.fiberMass,
    fiber, nativeStaticFiberUniform, div_eq_mul_inv]
  refine congrArg₂ (· * ·) (Finset.sum_congr ?_ (fun _ _ => rfl)) rfl
  ext H
  simp only [mem_filter]
  rfl

private theorem mixture_atom_eq (V : Type*) [Fintype V] [DecidableEq V]
    (w : ↥(feasibleSizes V) → ℝ) (hw : ∀ m, 0 ≤ w m) (hW : ∑ m, w m = 1)
    (G : NativeStaticCarrier V) :
    mixtureMass V w G = fullWeight (nativeStaticMixtureLaw V w hw hW) G := by
  classical
  simp [mixtureMass, fiber, fullWeight, nativeStaticMixtureLaw, nativeStaticFiberUniform, div_eq_mul_inv]
  rfl

private theorem deletionMass_eq_fullWeight (V : Type*) [Fintype V] [DecidableEq V]
    (G : NativeStaticCarrier V) :
    deletionMass V G = fullWeight (actualPhysicalStaticLaw V) G := by
  simp [deletionMass_eq_actual, fullWeight, actualPhysicalStaticLaw]

/-- The normalized centered four-cycle count converges in probability to eight thirds. -/
theorem centered_four_cycle_limit {W : ℕ → Type*} [∀ n, Fintype (W n)]
    [∀ n, DecidableEq (W n)] (hInf : Tendsto (fun n => Fintype.card (W n)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n =>
      ∑ G ∈ univ.filter (fun G : NativeStaticCarrier (W n) => ε ≤ |centeredC4Ratio G - 8 / 3|),
        deletionMass (W n) G) atTop (𝓝 0) := by
  have hn := (tendsto_add_atTop_nat 2).comp hInf
  exact ((uniformDeletion_C4_coefficient_eight_thirds ε hε).comp hn).congr
    (fun n => (centered_four_cycle_tail_eq (W n) ε).symm)

/-- The two full graph laws separate even when the distribution of their
edge count is identical. -/
theorem matched_edge_count_tv_one {W : ℕ → Type*} [∀ n, Fintype (W n)]
    [∀ n, DecidableEq (W n)] (hInf : Tendsto (fun n => Fintype.card (W n)) atTop atTop) :
    Tendsto (fun n => totalVariation (deletionMass (W n))
      (mixtureMass (W n) (edgeCountMass (W n)))) atTop (𝓝 1) := by
  simpa only [finiteTV, ← deletionMass_eq_fullWeight,
    ← matched_atom_eq, totalVariation, Nat.cast_ofNat] using uniformDeletion_matched_edge_count_tv_one hInf

/-- The literal terminal law separates from every probability mixture of
uniform laws on the nonempty parity-constrained exact-edge-count fibers. -/
theorem arbitrary_mixture_tv_one {W : ℕ → Type*} [∀ n, Fintype (W n)]
    [∀ n, DecidableEq (W n)] (hInf : Tendsto (fun n => Fintype.card (W n)) atTop atTop)
    (w : ∀ n, ↥(feasibleSizes (W n)) → ℝ)
    (hw : ∀ n m, 0 ≤ w n m) (hW : ∀ n, ∑ m, w n m = 1) :
    Tendsto (fun n => totalVariation (deletionMass (W n)) (mixtureMass (W n) (w n)))
      atTop (𝓝 1) := by
  simpa only [finiteTV, ← deletionMass_eq_fullWeight,
    ← mixture_atom_eq, totalVariation, Nat.cast_ofNat] using uniformDeletion_same_edge_count_mixture_tv_one hInf w hw hW

private theorem sum_edgeCountMass (V : Type*) [Fintype V] [DecidableEq V] :
    (∑ m, edgeCountMass V m) = ∑ G, deletionMass V G := by
  classical
  exact sum_fiberwise univ (edgeCountIndex V) (deletionMass V)

private theorem conditionalDistance_le_one (V : Type*) [Fintype V] [DecidableEq V]
    (hp : ∀ G, 0 ≤ deletionMass V G) (m : ↥(feasibleSizes V)) :
    conditionalDistance V m ≤ 1 := by
  classical
  let f := fiber V m
  let p := edgeCountMass V m
  have hp' : 0 ≤ p := sum_nonneg fun G _ => hp G
  have hf : 0 ≤ (f.card : ℝ) := Nat.cast_nonneg _
  unfold conditionalDistance
  change (∑ G ∈ f, |deletionMass V G / p - (1 : ℝ) / f.card|) / 2 ≤ 1
  have h := sum_le_sum (s := f) fun G _ =>
    (abs_sub (deletionMass V G / p) ((1 : ℝ) / f.card)).trans_eq (by
      rw [abs_of_nonneg (div_nonneg (hp G) hp'), abs_of_nonneg (div_nonneg zero_le_one hf)])
  have hA : (∑ G ∈ f, deletionMass V G / p) = p / p := by
    simp only [div_eq_mul_inv, ← sum_mul]
    rfl
  have hB : (∑ _G ∈ f, (1 : ℝ) / f.card) = (f.card : ℝ) / f.card := by
    rw [sum_const, nsmul_eq_mul, mul_one_div]
  rw [sum_add_distrib, hA, hB] at h
  have hLeft : p / p ≤ 1 := div_self_le_one p
  have hRight : (f.card : ℝ) / f.card ≤ 1 := div_self_le_one _
  linarith only [h, hLeft, hRight]

private theorem matched_distance_eq_average (V : Type*) [Fintype V] [DecidableEq V]
    (hp : ∀ G, 0 ≤ deletionMass V G) :
    totalVariation (deletionMass V) (mixtureMass V (edgeCountMass V)) =
      ∑ m, edgeCountMass V m * conditionalDistance V m := by
  classical
  unfold totalVariation
  rw [← sum_fiberwise (g := edgeCountIndex V)
    (f := fun G => |deletionMass V G - mixtureMass V (edgeCountMass V) G|),
    div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro m _
  rw [← div_eq_mul_inv]
  let f := fiber V m
  let p := edgeCountMass V m
  have hp' : 0 ≤ p := sum_nonneg fun G _ => hp G
  change (∑ G ∈ f, |deletionMass V G - mixtureMass V (edgeCountMass V) G|) / 2 =
    p * ((∑ G ∈ f, |deletionMass V G / p - (1 : ℝ) / f.card|) / 2)
  rw [← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun G hG => ?_
  have hSize := (mem_filter.mp hG).2
  have hMixture : mixtureMass V (edgeCountMass V) G = p / f.card := by
    unfold mixtureMass
    rw [hSize]
  have hCancel : p * (deletionMass V G / p) = deletionMass V G := by
    by_cases hZero : p = 0
    · have hLe : deletionMass V G ≤ p := single_le_sum (fun H _ => hp H) hG
      have hAt : deletionMass V G = 0 := le_antisymm (hLe.trans_eq hZero) (hp G)
      rw [hZero, hAt, zero_mul]
    · field_simp
  calc
    _ = |p * (deletionMass V G / p - (1 : ℝ) / f.card)| := by
      rw [hMixture, mul_sub, hCancel, mul_one_div]
    _ = _ := by rw [abs_mul, abs_of_nonneg hp']

set_option maxHeartbeats 1400000 in
private theorem conditional_tail_bound (V : Type*) [Fintype V] [DecidableEq V]
    (hp : ∀ G, 0 ≤ deletionMass V G) (htotal : ∑ G, deletionMass V G = 1)
    {ε : ℝ} (hε : 0 < ε) :
    (∑ m ∈ univ.filter (fun m => conditionalDistance V m ≤ 1 - ε), edgeCountMass V m) ≤
      (1 - totalVariation (deletionMass V) (mixtureMass V (edgeCountMass V))) / ε := by
  classical
  let e := univ.filter (fun m => conditionalDistance V m ≤ 1 - ε)
  have h0 (m : ↥(feasibleSizes V)) : 0 ≤ edgeCountMass V m :=
    sum_nonneg fun G _ => hp G
  have hDiff :
      1 - totalVariation (deletionMass V) (mixtureMass V (edgeCountMass V)) =
        ∑ m, (edgeCountMass V m - edgeCountMass V m * conditionalDistance V m) := by
    rw [matched_distance_eq_average V hp, sum_sub_distrib, sum_edgeCountMass V, htotal]
  apply (le_div_iff₀ hε).2
  rw [hDiff, sum_mul]
  calc
    (∑ m ∈ e, edgeCountMass V m * ε) ≤
        ∑ m ∈ e, (edgeCountMass V m - edgeCountMass V m * conditionalDistance V m) := by
      refine sum_le_sum fun m hm => ?_
      have h := (mem_filter.mp hm).2
      nlinarith only [mul_le_mul_of_nonneg_left h (h0 m)]
    _ ≤ ∑ m, (edgeCountMass V m - edgeCountMass V m * conditionalDistance V m) := by
      refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ => ?_
      have h := mul_le_mul_of_nonneg_left (conditionalDistance_le_one V hp m) (h0 m)
      simpa only [sub_nonneg, mul_one] using h

private theorem conditional_tv_one_of_matched {W : ℕ → Type*} [∀ n, Fintype (W n)]
    [∀ n, DecidableEq (W n)] (hp : ∀ n G, 0 ≤ deletionMass (W n) G)
    (htotal : ∀ n, ∑ G, deletionMass (W n) G = 1)
    (hMatched : Tendsto (fun n => totalVariation (deletionMass (W n))
      (mixtureMass (W n) (edgeCountMass (W n)))) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n =>
      ∑ m ∈ univ.filter (fun m => conditionalDistance (W n) m ≤ 1 - ε),
        edgeCountMass (W n) m) atTop (𝓝 0) := by
  have hUpper := ((hMatched.const_sub (1 : ℝ)).div
    (tendsto_const_nhds (x := ε)) hε.ne')
  rw [sub_self, zero_div] at hUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
  · exact Eventually.of_forall fun n => sum_nonneg fun m _ => sum_nonneg fun G _ => hp n G
  · exact Eventually.of_forall fun n => conditional_tail_bound (W n) (hp n) (htotal n) hε

/-- Given the observed terminal edge count, the conditional distance from
the uniform graph on that fiber converges in probability to one. -/
theorem conditional_tv_one {W : ℕ → Type*} [∀ n, Fintype (W n)] [∀ n, DecidableEq (W n)]
    (hInf : Tendsto (fun n => Fintype.card (W n)) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n =>
      ∑ m ∈ univ.filter (fun m => conditionalDistance (W n) m ≤ 1 - ε),
        edgeCountMass (W n) m) atTop (𝓝 0) := by
  refine conditional_tv_one_of_matched (fun n G => ?_) (fun n => ?_)
    (matched_edge_count_tv_one hInf) hε
  · rw [deletionMass_eq_actual]
    exact actualPhysicalStaticMass_nonneg (W n) G
  · simp_rw [deletionMass_eq_actual]
    exact actualPhysicalStaticMass_total (W n)

end

end Palomar.TriangleWhole

module

-- Source only. The native short score reindexes to genuine physical words with directed endpoints.
public import TrueFourCycleAdjacentOpenShortPhysicalMatrix
public import TrueFourCycleAdjacentOpenAnchoredWordChart
public import TrueFourCycleAdjacentOpenExactLogSquareCut
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.PrefixMixture
open scoped Classical BigOperators Topology
noncomputable section
local instance (n L v a b : ℕ) : Fintype (ValidAnchoredInitialLink n L v a b) := Fintype.ofFinite _
local instance (g : Graph) (v : GraphVertex g) (D : ℝ) (L a b : ℕ) :
    Fintype (AdjacentAnchoredPhysicalWord g v D L a b) := by
  unfold AdjacentAnchoredPhysicalWord AdjacentOpenRealWord
  exact Fintype.ofFinite _

def adjacentOpenActualShortLengths (n : ℕ) : Finset ℕ :=
  (Finset.range (adjacentOpenNativeLongStart n)).filter (fun L=>2≤L)

theorem eventually_adjacent_open_short_lengths_exact :
    ∀ᶠ n : ℕ in atTop,
      (adjacentOpenNativeActiveLengths n).filter (fun L=>L<adjacentOpenNativeLongStart n) =
        adjacentOpenActualShortLengths n := by
  filter_upwards [eventually_adjacent_open_exact_log_square_cut] with n hn
  ext L
  simp only [adjacentOpenNativeActiveLengths,adjacentOpenActualShortLengths,mem_filter,mem_range]
  constructor
  · rintro ⟨⟨_,hL,_⟩,hM⟩
    exact ⟨hM,hL⟩
  · rintro ⟨hM,hL⟩
    have hD : 4*L≤nativeTerminalDepth n := (hn.2.2.2 L hM).2.2.1
    exact ⟨⟨by omega,hL,hD⟩,hM⟩

theorem adjacent_open_native_short_physical_roster {n : ℕ} (D : ℝ) (hD : D≠0)
    (hist : PrefixTrace (lowerCommonSteps n)) (w : AdjacentWedgeKey n)
    (hv : w.v.val∈graphEndpoints (host (physicalCompleteGraph n) hist))
    (hLengths : (adjacentOpenNativeActiveLengths n).filter (fun L=>L<adjacentOpenNativeLongStart n)=
      adjacentOpenActualShortLengths n)
    (hG : ∀ e∈(host (physicalCompleteGraph n) hist).toFinset,e.1<e.2)
    (hN : ∀ e∈(host (physicalCompleteGraph n) hist).toFinset,e.2<n) :
    let g := host (physicalCompleteGraph n) hist
    let u : GraphVertex g := ⟨w.v.val,hv⟩
    nativeAdjacentEffectiveBelowLogSquare w hist =
      ∑ L∈adjacentOpenActualShortLengths n,∑ x : AdjacentAnchoredPhysicalWord g u D L w.a.val w.c.val,
        if hL : 2≤L then
          let X := adjacentAnchoredPhysicalToGenuine L u (n:=n) hL hG hN x
          nativeOpenWedgeCanonicalEffectiveCell n w.triangle w.v.val X.val.val.val w.roots (fun _=>1) hist
        else 0 := by
  intro g u
  unfold nativeAdjacentEffectiveBelowLogSquare
  unfold adjacentOpenNativeLongStart at hLengths
  rw [hLengths]
  apply sum_congr rfl
  intro L hL
  have hLL : 2≤L := (mem_filter.mp hL).2
  have h := adjacent_open_canonical_sum_live_subtype w hist hLL
  dsimp only at h
  rw [h]
  simp only [dite_eq_left hLL]
  let e := adjacentAnchoredGenuinePhysicalEquiv L u (n:=n) (a:=w.a.val) (c:=w.c.val)
    hD hLL hG hN
  let F (X : AdjacentAnchoredGenuinePath n g L w.v.val w.a.val w.c.val) :=
    nativeOpenWedgeCanonicalEffectiveCell n w.triangle w.v.val X.val.val.val w.roots (fun _=>1) hist
  let : Fintype (AdjacentAnchoredGenuinePath n g L w.v.val w.a.val w.c.val) := by
    change Fintype {x : ValidAnchoredInitialLink n L w.v.val w.a.val w.c.val //
      adjacentLiteralOpenCellLive g w.v.val x.val.val}
    infer_instance
  exact (Equiv.sum_comp e.symm F).symm

/-- The common lifetime field on the native roster uses the same named
physical spoke at every position, not merely an isomorphic collection. -/
theorem adjacent_open_native_word_law_rigid
    {n L : ℕ} {g : Graph} (u : GraphVertex g) {D : ℝ} {a c : ℕ}
    (hD : D≠0) (hL : 2≤L) (hG : ∀ e∈g.toFinset,e.1<e.2)
    (hN : ∀ e∈g.toFinset,e.2<n) (x : AdjacentAnchoredPhysicalWord g u D L a c) :
    let X := adjacentAnchoredPhysicalToGenuine L u (n:=n) hL hG hN x
    adjacentOpenLabelsEmbedding g u L (adjacentAnchoredGenuineLabels X)=x.val.val := by
  intro X
  exact congrArg Subtype.val ((adjacentOpenNamedWordEquiv g u L hD hG).right_inv x.val)

#print axioms eventually_adjacent_open_short_lengths_exact
#print axioms adjacent_open_native_short_physical_roster
#print axioms adjacent_open_native_word_law_rigid
end
end JSP960.TrueFourCycle

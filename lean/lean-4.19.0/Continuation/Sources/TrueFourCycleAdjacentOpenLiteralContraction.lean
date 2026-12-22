module

-- Source-only: exact signed four-label contraction on the genuine jointly open slice.
public import TrueFourCycleAdjacentOffCanonicalSplit
public import TrueFourCycleAdjacentCycleFold
public import TrueFourCycleAdjacentNativeIdentification
public import TrueFourCycleRawProxyTerminalRank
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly Finset
open scoped BigOperators Classical
noncomputable section
local instance (n : ℕ) : Fintype (AdjacentWedgeKey n) := by
  unfold AdjacentWedgeKey
  exact Fintype.ofFinite _

theorem native_off_marginal_eq_raw_at_open_rim {n : ℕ}
    (T : Finset Offer) (g : Graph) (a b c d : Fin n)
    (hac : a≠c) (hbd : b≠d) (ha : edge a.val c.val∉g) (hb : edge b.val d.val∉g)
    (j : Fin 4) :
    suffixMarginal (suffixLaw T g) (nativeRimOffReadout T g a b c d) j =
      rawResourceMarginal (liveProposals T g) g (nativeRimEdges a b c d j) 1 := by
  rw [raw_proxy_full_at_one_is_terminal_conditional]
  unfold suffixMarginal
  apply congrArg (mean (suffixLaw T g))
  funext r
  unfold nativeRimOffReadout
  rw [native_full_off_rank_is_on_of_missing_diagonals T g a b c d hac hbd ha hb]
  by_cases h : nativeRimEdges a b c d j∈suffixTerminal T g r <;> simp [h,bit,pind]

def nativeAdjacentOpenFixedRim (n : ℕ) (g : Graph) (a b c d : Fin n) : ℝ :=
  if distinctCycle a b c d ∧ edge a.val c.val∉g ∧ edge b.val d.val∉g then
    suffixPartitionContribution (suffixLaw (physicalCompleteOffers n) g)
      (nativeRimOffReadout (physicalCompleteOffers n) g a b c d) (nativePrefixMeanDensity n g) {0,1}
  else 0

def nativeAdjacentTruePassive {n : ℕ} (g : Graph) (u w : Fin n) : ℝ :=
  rawResourceMarginal (liveProposals (physicalCompleteOffers n) g) g (edge u.val w.val) 1-
    nativePrefixMeanDensity n g

theorem native_adjacent_open_first_pair_exact (n : ℕ)
    (h : PrefixTrace (lowerCommonSteps n))
    (hGood : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h)
    (w : AdjacentWedgeKey n) (d : Fin n) (hd : d∈openWedgeFourthLabels w.v w.a w.c) :
    let g := host (physicalCompleteGraph n) h
    nativeAdjacentOpenFixedRim n g w.a w.v w.c d =
      if edge w.a.val w.c.val∉g ∧ edge w.v.val d.val∉g then
        nativeAdjacentTrueByKey w h*
          (nativeAdjacentTruePassive g w.c d*nativeAdjacentTruePassive g d w.a)
      else 0 := by
  intro g
  have hW : w.v≠w.a ∧ w.v≠w.c ∧ w.a≠w.c := w.property
  have hD := (distinct_cycle_iff_wedge_and_fourth w.a w.v w.c d).mpr ⟨hW,hd⟩
  by_cases ho : edge w.a.val w.c.val∉g ∧ edge w.v.val d.val∉g
  · rw [ite_eq_left ho]
    unfold nativeAdjacentOpenFixedRim
    rw [ite_eq_left ⟨hD,ho.1,ho.2⟩]
    unfold suffixPartitionContribution
    have hpairs : ({0,1}:Finset (Fin 4))ᶜ={2,3} := by decide
    have hNe : (2:Fin 4)∉({3}:Finset (Fin 4)) := by decide
    have hJ : suffixCenteredMoment (suffixLaw (physicalCompleteOffers n) g)
        (nativeRimOffReadout (physicalCompleteOffers n) g w.a w.v w.c d) {0,1} =
          nativeAdjacentTrueByKey w h := by
      exact actual_full_off_first_two_eq_open_wedge n w.triangle w.a w.v w.c d h
        hD w.triangle_verts hGood ho.1 ho.2
    rw [hJ,hpairs,Finset.prod_insert hNe,Finset.prod_singleton,
      native_off_marginal_eq_raw_at_open_rim (physicalCompleteOffers n) g w.a w.v w.c d
        hD.2.1 hD.2.2.2.2.1 ho.1 ho.2 (2:Fin 4),
      native_off_marginal_eq_raw_at_open_rim (physicalCompleteOffers n) g w.a w.v w.c d
        hD.2.1 hD.2.2.2.2.1 ho.1 ho.2 (3:Fin 4)]
    rfl
  · simp [nativeAdjacentOpenFixedRim,hD,ho]

theorem native_adjacent_off_four_rotate_unmasked (n : ℕ) (g : Graph) (p : ℝ)
    (a b c d : Fin n) :
    nativeRimAdjacentOff (physicalCompleteOffers n) g p a b c d =
      suffixPartitionContribution (suffixLaw (physicalCompleteOffers n) g)
        (nativeRimOffReadout (physicalCompleteOffers n) g a b c d) p {0,1}+
      suffixPartitionContribution (suffixLaw (physicalCompleteOffers n) g)
        (nativeRimOffReadout (physicalCompleteOffers n) g b c d a) p {0,1}+
      suffixPartitionContribution (suffixLaw (physicalCompleteOffers n) g)
        (nativeRimOffReadout (physicalCompleteOffers n) g c d a b) p {0,1}+
      suffixPartitionContribution (suffixLaw (physicalCompleteOffers n) g)
        (nativeRimOffReadout (physicalCompleteOffers n) g d a b c) p {0,1} := by
  let T := physicalCompleteOffers n
  have h01 : ({0,1}:Finset (Fin 4)).map (finRotate 4).toEmbedding={1,2} := by decide
  have h12 : ({1,2}:Finset (Fin 4)).map (finRotate 4).toEmbedding={2,3} := by decide
  have h23 : ({2,3}:Finset (Fin 4)).map (finRotate 4).toEmbedding={3,0} := by decide
  have h₁ := adjacent_native_partition_rotate T g p a b c d ({0,1}:Finset (Fin 4))
  have h₂a := adjacent_native_partition_rotate T g p b c d a ({0,1}:Finset (Fin 4))
  have h₂b := adjacent_native_partition_rotate T g p a b c d ({1,2}:Finset (Fin 4))
  have h₃a := adjacent_native_partition_rotate T g p c d a b ({0,1}:Finset (Fin 4))
  have h₃b := adjacent_native_partition_rotate T g p b c d a ({1,2}:Finset (Fin 4))
  have h₃c := adjacent_native_partition_rotate T g p a b c d ({2,3}:Finset (Fin 4))
  rw [h01] at h₁ h₂a h₃a
  rw [h12] at h₂b h₃b
  rw [h23] at h₃c
  have hPairs : adjacentRimPairs =
      ({{0,1},{1,2},{2,3},{3,0}}:Finset (Finset (Fin 4))) := by decide
  have hD₁ : ({0,1}:Finset (Fin 4))∉({{1,2},{2,3},{3,0}}:Finset (Finset (Fin 4))) := by decide
  have hD₂ : ({1,2}:Finset (Fin 4))∉({{2,3},{3,0}}:Finset (Finset (Fin 4))) := by decide
  have hD₃ : ({2,3}:Finset (Fin 4))∉({{3,0}}:Finset (Finset (Fin 4))) := by decide
  unfold nativeRimAdjacentOff
  rw [hPairs,Finset.sum_insert hD₁,Finset.sum_insert hD₂,Finset.sum_insert hD₃,Finset.sum_singleton,
    h₁,h₂a.trans h₂b,h₃a.trans (h₃b.trans h₃c)]
  ring

theorem native_adjacent_open_all_eq_four (n : ℕ) (g : Graph) :
    cycleFold (nativeAdjacentOpenAllRim n g)=4*cycleFold (nativeAdjacentOpenFixedRim n g) := by
  have h : nativeAdjacentOpenAllRim n g =
      fun a b c d=>nativeAdjacentOpenFixedRim n g a b c d+
        rotateF (nativeAdjacentOpenFixedRim n g) a b c d+
        rotateF (rotateF (nativeAdjacentOpenFixedRim n g)) a b c d+
        rotateF (rotateF (rotateF (nativeAdjacentOpenFixedRim n g))) a b c d := by
    funext a b c d
    let K (a b c d : Fin n) : Prop :=
      distinctCycle a b c d ∧ edge a.val c.val∉g ∧ edge b.val d.val∉g
    have hk (a b c d : Fin n) : K a b c d ↔ K b c d a := by
      unfold K
      rw [distinctCycle_rotate a b c d,edge_comm c.val a.val]
      exact and_congr_right (fun _=>and_comm)
    have h₂ := (hk a b c d).trans (hk b c d a)
    have h₃ := h₂.trans (hk c d a b)
    unfold rotateF nativeAdjacentOpenAllRim nativeAdjacentOpenFixedRim
    change (if K a b c d then _ else 0)=
      (if K a b c d then _ else 0)+(if K b c d a then _ else 0)+
      (if K c d a b then _ else 0)+(if K d a b c then _ else 0)
    by_cases hg : K a b c d
    · simp only [ite_eq_left hg,ite_eq_left ((hk a b c d).mp hg),ite_eq_left (h₂.mp hg),ite_eq_left (h₃.mp hg)]
      exact native_adjacent_off_four_rotate_unmasked n g (nativePrefixMeanDensity n g) a b c d
    · simp only [ite_eq_right hg,ite_eq_right (fun u=>hg ((hk a b c d).mpr u)),
        ite_eq_right (fun u=>hg (h₂.mpr u)),ite_eq_right (fun u=>hg (h₃.mpr u)),add_zero]
  rw [h]
  exact cycleFold_rots4 _

theorem native_adjacent_open_exact_actual_wedge_contraction (n : ℕ)
    (h : PrefixTrace (lowerCommonSteps n))
    (hGood : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h) :
    let g := host (physicalCompleteGraph n) h
    cycleFold (nativeAdjacentOpenAllRim n g) =
      4*(∑ w : AdjacentWedgeKey n,∑ d∈openWedgeFourthLabels w.v w.a w.c,
        if edge w.a.val w.c.val∉g ∧ edge w.v.val d.val∉g then
          nativeAdjacentTrueByKey w h*
            (nativeAdjacentTruePassive g w.c d*nativeAdjacentTruePassive g d w.a) else 0) := by
  intro g
  rw [native_adjacent_open_all_eq_four,cycle_fold_eq_adjacent_key_fourths]
  apply congrArg (fun x : ℝ=>4*x)
  exact Finset.sum_congr rfl (fun w _=>Finset.sum_congr rfl
    (fun d hd=>native_adjacent_open_first_pair_exact n h hGood w d hd))

#print axioms native_adjacent_open_exact_actual_wedge_contraction
end
end JSP960.TrueFourCycle

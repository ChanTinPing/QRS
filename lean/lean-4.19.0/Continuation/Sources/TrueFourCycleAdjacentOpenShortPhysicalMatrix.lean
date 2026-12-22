module

-- Source only. Exact native short kernel and comparison share one physical missing mask.
public import TrueFourCycleAdjacentOpenNativeLongCut
public import TrueFourCycleAdjacentOpenSignedActualStar
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix Set Finset
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture
open scoped Classical BigOperators
noncomputable section
local instance (n : ℕ) : Fintype (AdjacentWedgeKey n) := by
  unfold AdjacentWedgeKey
  exact Fintype.ofFinite _
local instance (n L v a b : ℕ) : Fintype (ValidAnchoredInitialLink n L v a b) := Fintype.ofFinite _

def adjacentOpenNativeShortPhysical {n : ℕ} (hist : PrefixTrace (lowerCommonSteps n))
    (hG : ∀ e∈(host (physicalCompleteGraph n) hist).toFinset,e.1<e.2)
    (hN : ∀ e∈(host (physicalCompleteGraph n) hist).toFinset,e.2<n)
    (u : GraphVertex (host (physicalCompleteGraph n) hist)) :
    Matrix (effectivePhysicalSpoke (host (physicalCompleteGraph n) hist) u)
      (effectivePhysicalSpoke (host (physicalCompleteGraph n) hist) u) ℝ :=
  let G := host (physicalCompleteGraph n) hist
  let v : Fin n := ⟨u.val,effective_physical_graph_vertex_bound n G u hG hN⟩
  let ℓ := effectivePhysicalRimOf n G u hG hN
  fun a c=>adjacentOpenDenseWedge (fun w=>nativeAdjacentEffectiveBelowLogSquare w hist) v (ℓ a) (ℓ c)

private theorem adjacent_open_native_short_support {n : ℕ}
    (hist : PrefixTrace (lowerCommonSteps n)) (w : AdjacentWedgeKey n)
    (hNo : ¬(w.a∈adjacentLocalLiveNbr (host (physicalCompleteGraph n) hist) w.v ∧
      w.c∈adjacentLocalLiveNbr (host (physicalCompleteGraph n) hist) w.v ∧
      edge w.a.val w.c.val∉(host (physicalCompleteGraph n) hist).toFinset)) :
    nativeAdjacentEffectiveBelowLogSquare w hist=0 := by
  unfold nativeAdjacentEffectiveBelowLogSquare
  apply sum_eq_zero
  intro L hL
  have hLen : 2≤L := (mem_filter.mp (mem_filter.mp hL).1).2.1
  rw [adjacent_open_canonical_sum_live_subtype w hist hLen]
  apply sum_eq_zero
  intro x _
  let G := host (physicalCompleteGraph n) hist
  have hA : w.a∈adjacentLocalLiveNbr G w.v := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,w.property.1,?_⟩
    have hh := x.property.1 0
    change edge w.v.val (x.val.val.val 0)∈G.toFinset at hh
    rwa [x.val.val.property.1] at hh
  have hC : w.c∈adjacentLocalLiveNbr G w.v := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,w.property.2.1,?_⟩
    have hh := x.property.1 (Fin.last L)
    change edge w.v.val (x.val.val.val (Fin.last L))∈G.toFinset at hh
    rwa [x.val.val.property.2.1] at hh
  have ho : edge w.a.val w.c.val∈G.toFinset := not_not.mp (fun hn=>hNo ⟨hA,hC,hn⟩)
  have hf : conePathClosure x.val.val.val=edge w.a.val w.c.val := by
    unfold conePathClosure
    rw [x.val.val.property.1,x.val.val.property.2.1]
  unfold nativeOpenWedgeCanonicalEffectiveCell
  dsimp only
  rw [ite_eq_right fun h=>h.2.1 (hf.symm ▸ ho)]

/-- Neither side acquires an endpoint pair merely by adding the
virtual closing edge. The exact actual wedge score is the pullback
of one fixed matrix for each real anchor. -/
theorem adjacent_open_native_short_eq_physical {n : ℕ}
    (hist : PrefixTrace (lowerCommonSteps n))
    (hG : ∀ e∈(host (physicalCompleteGraph n) hist).toFinset,e.1<e.2)
    (hN : ∀ e∈(host (physicalCompleteGraph n) hist).toFinset,e.2<n)
    (w : AdjacentWedgeKey n) :
    let G := host (physicalCompleteGraph n) hist
    nativeAdjacentEffectiveBelowLogSquare w hist =
      adjacentOpenActualSignedStars G hG hN (adjacentOpenNativeShortPhysical hist hG hN) w := by
  intro G
  by_cases hKeep : w.a∈adjacentLocalLiveNbr G w.v ∧ w.c∈adjacentLocalLiveNbr G w.v ∧ edge w.a.val w.c.val∉G.toFinset
  · have ⟨ha,hc,_⟩ := hKeep
    have hv : w.v.val∈graphEndpoints G := adjacent_live_anchor_exists ha
    let E := adjacentOpenPhysicalNeighborEquiv G w.v hv hG hN
    let u : GraphVertex G := ⟨w.v.val,hv⟩
    have hLeft : effectivePhysicalRimOf n G u hG hN (E ⟨w.a,ha⟩)=w.a := by
      apply Fin.ext
      change offEndpoint w.v.val (edge w.v.val w.a.val)=w.a.val
      exact offEndpoint_of_spoke _ _ (fun h=>w.property.1 (Fin.ext h))
    have hRight : effectivePhysicalRimOf n G u hG hN (E ⟨w.c,hc⟩)=w.c := by
      apply Fin.ext
      change offEndpoint w.v.val (edge w.v.val w.c.val)=w.c.val
      exact offEndpoint_of_spoke _ _ (fun h=>w.property.2.1 (Fin.ext h))
    have hV : (⟨u.val,effective_physical_graph_vertex_bound n G u hG hN⟩ : Fin n)=w.v := Fin.ext rfl
    unfold adjacentOpenActualSignedStars adjacentOpenSignedStarPullback
    simp only [dite_eq_left hKeep,dite_eq_left hv]
    change _ = adjacentOpenDenseWedge (fun z=>nativeAdjacentEffectiveBelowLogSquare z hist)
      ⟨u.val,effective_physical_graph_vertex_bound n G u hG hN⟩
      (effectivePhysicalRimOf n G u hG hN (E ⟨w.a,ha⟩))
      (effectivePhysicalRimOf n G u hG hN (E ⟨w.c,hc⟩))
    rw [hV,hLeft,hRight]
    unfold adjacentOpenDenseWedge
    rw [dite_eq_left (show w.v≠w.a ∧ w.v≠w.c ∧ w.a≠w.c from w.property)]
    rfl
  · unfold adjacentOpenActualSignedStars adjacentOpenSignedStarPullback
    rw [dite_eq_right hKeep]
    exact adjacent_open_native_short_support hist w hKeep

theorem adjacent_open_physical_pullback_sub {n : ℕ} (G : Graph)
    (hG : ∀ e∈G.toFinset,e.1<e.2) (hN : ∀ e∈G.toFinset,e.2<n)
    (M N : (u : GraphVertex G)→Matrix (effectivePhysicalSpoke G u) (effectivePhysicalSpoke G u) ℝ)
    (w : AdjacentWedgeKey n) :
    adjacentOpenActualSignedStars G hG hN (fun u=>M u-N u) w =
      adjacentOpenActualSignedStars G hG hN M w-adjacentOpenActualSignedStars G hG hN N w := by
  by_cases h : w.a∈adjacentLocalLiveNbr G w.v ∧ w.c∈adjacentLocalLiveNbr G w.v ∧ edge w.a.val w.c.val∉G.toFinset
  · have hv : w.v.val∈graphEndpoints G := adjacent_live_anchor_exists h.1
    simp only [adjacentOpenActualSignedStars,adjacentOpenSignedStarPullback,dite_eq_left h,dite_eq_left hv,Matrix.sub_apply]
  · simp only [adjacentOpenActualSignedStars,adjacentOpenSignedStarPullback,dite_eq_right h,sub_zero]

#print axioms adjacent_open_native_short_eq_physical
#print axioms adjacent_open_physical_pullback_sub
end
end JSP960.TrueFourCycle

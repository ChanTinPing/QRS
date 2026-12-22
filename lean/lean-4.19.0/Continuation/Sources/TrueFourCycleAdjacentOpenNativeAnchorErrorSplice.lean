module

-- Source only. Assemble native short/long correction after the literal missing physical mask.
public import TrueFourCycleAdjacentOpenShortPhysicalMatrix
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PreparedCalibration
open scoped Classical BigOperators Topology
noncomputable section
local instance (n : ℕ) : Fintype (AdjacentWedgeKey n) := by
  unfold AdjacentWedgeKey
  exact Fintype.ofFinite _

def adjacentOpenPhysicalMissingPair (g : Graph) (u : GraphVertex g)
    (a c : effectivePhysicalSpoke g u) : Prop :=
  a≠c ∧ edge (offEndpoint u.val a.val.val) (offEndpoint u.val c.val.val)∉g.toFinset

def adjacentOpenMaskPhysical {g : Graph} {u : GraphVertex g}
    (A : Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ) :
    Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ :=
  fun a c=>if adjacentOpenPhysicalMissingPair g u a c then A a c else 0

/-- A physical short-error bound is needed on the missing endpoint
pairs only. Explicitly mask the matrix before using its summed norm;
the ambient occupied pairs and repeated endpoints have zero pay. -/
theorem adjacent_open_physical_pullback_mask_eq {n : ℕ} (G : Graph)
    (hG : ∀ e∈G.toFinset,e.1<e.2) (hN : ∀ e∈G.toFinset,e.2<n)
    (A : (u : GraphVertex G)→Matrix (effectivePhysicalSpoke G u) (effectivePhysicalSpoke G u) ℝ)
    (w : AdjacentWedgeKey n) :
    adjacentOpenActualSignedStars G hG hN (fun u=>adjacentOpenMaskPhysical (A u)) w =
      adjacentOpenActualSignedStars G hG hN A w := by
  by_cases h : w.a∈adjacentLocalLiveNbr G w.v ∧ w.c∈adjacentLocalLiveNbr G w.v ∧ edge w.a.val w.c.val∉G.toFinset
  · have hv : w.v.val∈graphEndpoints G := adjacent_live_anchor_exists h.1
    let E := adjacentOpenPhysicalNeighborEquiv G w.v hv hG hN
    let a := E ⟨w.a,h.1⟩
    let b := E ⟨w.c,h.2.1⟩
    have hDiff : a≠b := by
      intro hh
      exact w.property.2.2 (congrArg Subtype.val (E.injective hh))
    have hA : offEndpoint w.v.val a.val.val=w.a.val := by
      change offEndpoint w.v.val (edge w.v.val w.a.val)=w.a.val
      exact offEndpoint_of_spoke _ _ (fun h=>w.property.1 (Fin.ext h))
    have hB : offEndpoint w.v.val b.val.val=w.c.val := by
      change offEndpoint w.v.val (edge w.v.val w.c.val)=w.c.val
      exact offEndpoint_of_spoke _ _ (fun h=>w.property.2.1 (Fin.ext h))
    have hKeep : adjacentOpenPhysicalMissingPair G ⟨w.v.val,hv⟩ a b := by
      refine ⟨hDiff,?_⟩
      change edge (offEndpoint w.v.val a.val.val) (offEndpoint w.v.val b.val.val)∉G.toFinset
      rw [hA,hB]
      exact h.2.2
    simp only [adjacentOpenActualSignedStars,adjacentOpenSignedStarPullback,dite_eq_left h,dite_eq_left hv]
    change (if adjacentOpenPhysicalMissingPair G ⟨w.v.val,hv⟩ a b then A ⟨w.v.val,hv⟩ a b else 0)=A ⟨w.v.val,hv⟩ a b
    rw [ite_eq_left hKeep]
  · simp only [adjacentOpenActualSignedStars,adjacentOpenSignedStarPullback,dite_eq_right h]

set_option maxHeartbeats 4500000 in
/-- Literal native effective kernel versus any signed physical
replacement, with only n·degree here. The long loss remains the
genuine earlier process compilation, not a comparison-law tail. -/
theorem eventually_adjacent_open_native_anchor_error_splice (B : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ hist : PrefixTrace (lowerCommonSteps n),
      let G := host (physicalCompleteGraph n) hist
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) hist →
      NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) G →
      0<lowerCommonD n →
      ∀ (hG : ∀ e∈G.toFinset,e.1<e.2) (hN : ∀ e∈G.toFinset,e.2<n)
        (M : (u : GraphVertex G)→Matrix (effectivePhysicalSpoke G u) (effectivePhysicalSpoke G u) ℝ)
        (J W : ℝ),0≤J → 0≤W →
      (∀ j : Fin n,((adjacentLocalLiveNbr G j).card:ℝ)≤J) →
      (∀ u : GraphVertex G,
        (∑ i : effectivePhysicalSpoke G u,∑ j : effectivePhysicalSpoke G u,
          if adjacentOpenPhysicalMissingPair G u i j then
            |adjacentOpenNativeShortPhysical hist hG hN u i j-M u i j| else 0)≤
          (Fintype.card (effectivePhysicalSpoke G u):ℝ)*W) →
      (∑ w : AdjacentWedgeKey n,|nativeAdjacentEffectiveByKey w hist-
        adjacentOpenActualSignedStars G hG hN M w|)≤(n:ℝ)^(-B)+(n:ℝ)*J*W := by
  filter_upwards [eventually_adjacent_open_native_omit_long_absolute B] with n hCut
  intro hist G hGood hNative hD hG hN M J W hJ hW hDeg hErr
  let A (u : GraphVertex G) := adjacentOpenNativeShortPhysical hist hG hN u-M u
  let P (u : GraphVertex G) := adjacentOpenMaskPhysical (A u)
  have hCor (u : GraphVertex G) : (∑ i,∑ j,|P u i j|)≤
      (Fintype.card (effectivePhysicalSpoke G u):ℝ)*W := by
    have h (i j : effectivePhysicalSpoke G u) : |P u i j|=
        if adjacentOpenPhysicalMissingPair G u i j then
          |adjacentOpenNativeShortPhysical hist hG hN u i j-M u i j| else 0 := by
      change |if adjacentOpenPhysicalMissingPair G u i j then
        adjacentOpenNativeShortPhysical hist hG hN u i j-M u i j else 0| = _
      split_ifs <;> simp
    simp_rw [h]
    exact hErr u
  have hBound := adjacent_open_actual_signed_stars_mass G hG hN P hJ hW hDeg hCor
  have hPt (w : AdjacentWedgeKey n) :
      adjacentOpenActualSignedStars G hG hN P w=nativeAdjacentEffectiveBelowLogSquare w hist-
        adjacentOpenActualSignedStars G hG hN M w := by
    rw [show adjacentOpenActualSignedStars G hG hN P w =
        adjacentOpenActualSignedStars G hG hN A w from
        adjacent_open_physical_pullback_mask_eq G hG hN A w]
    unfold A
    rw [adjacent_open_physical_pullback_sub,←adjacent_open_native_short_eq_physical hist hG hN]
  calc
    _ ≤ ∑ w : AdjacentWedgeKey n,(
        |nativeAdjacentEffectiveByKey w hist-nativeAdjacentEffectiveBelowLogSquare w hist|+
        |adjacentOpenActualSignedStars G hG hN P w|) := by
      apply sum_le_sum
      intro w _
      rw [hPt]
      exact abs_sub_le _ _ _
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add (hCut hist hGood hNative hD) hBound

#print axioms eventually_adjacent_open_native_anchor_error_splice
end
end JSP960.TrueFourCycle

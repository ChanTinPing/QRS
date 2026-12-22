module

public import TerminalDegreeLateEnergyPortableMovingRows
public import TerminalDegreeLateEnergyPortableFinish
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive
open Finset Filter Topology CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival PrefixMixture PrefixExpectation GlobalRankLaw Catalog FirstMoment IntegerCut JointRankLaw RankPermutation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Classical Topology
noncomputable section

def lateDegreePortablePhysicalCap (η : ℝ) (n i : ℕ) (G : Graph) : Prop :=
  ∀ v∈range n,i≤actualCut η n → (degree G v:ℝ)≤3*((n:ℝ)*sharedBFLp n i)

theorem eventually_portable_rows_failure_from_strips (η a γ : ℝ) (M : ℕ) (hM : 3≤M)
    (hη : 0≤η) (hη1 : η≤1/2) (hMcut : 1/(M:ℝ)≤η) (hGap : a<γ) :
    ∀ᶠ n : ℕ in atTop,
      trackingHit (physicalCompleteOffers n) ∅ (fun z=>actualCut η n≤z.index)
        (fun z=>¬portableLiveRowGuard η n ((n:ℝ)^(-a)) z.index z.graph) (actualCut η n)
        (physicalCompleteTrackingState n)≤
      trackingHit (physicalCompleteOffers n) ∅ (fun z=>actualCut η n≤z.index)
        (fun z=>¬portableBFLBeforeStrips η n M γ z.index z.graph) (actualCut η n)
        (physicalCompleteTrackingState n) := by
  filter_upwards [eventually_portable_live_row_from_strips η a γ M hM hη hη1 hMcut hGap] with n h
  exact trackingHit_mono _ _ _ _ _ (fun z hz hb=>hz (h z.index z.graph hb)) _ _

set_option maxHeartbeats 1800000 in
theorem eventually_portable_terminal_guard_from_strips (η a b γ : ℝ) (M j : ℕ) (hM : 3≤M)
    (hη : 0≤η) (hη1 : η<1/2) (hMcut : 1/(M:ℝ)≤η) (hGap : a<γ)
    (hb : 0<b) (hb4 : b<1/4) (hba : b<a) (haη : a≤2*η) (q : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      prob (prefixLaw (physicalCompleteOffers n) (actualCut η n) (physicalCompleteGraph n))
        (fun w=>decide (¬traceGood (lateDegreePortableGuard η a j n) 0 (physicalCompleteGraph n) w)) ≤
      trackingHit (physicalCompleteOffers n) ∅ (fun z=>actualCut η n≤z.index)
        (fun z=>¬portableBFLBeforeStrips η n M γ z.index z.graph) (actualCut η n)
        (physicalCompleteTrackingState n)+3*(n:ℝ)^(-q) := by
  let R := 2^(j+1)-3
  filter_upwards [eventually_portable_rows_failure_from_strips η a γ M hM hη hη1.le hMcut hGap,
    eventually_portable_degree_cap_before_rows hη hη1.le hb hb4 hba q,
    t4_eventually_portable_superwheel_gate (lt_trans hb hba) haη hη1 R,
    t4_superwheel_error_eventually R q] with n hRow hDeg hWheel hWerr
  let T := physicalCompleteOffers n
  let H := actualCut η n
  let g := physicalCompleteGraph n
  let s := physicalCompleteTrackingState n
  let G (z : TrackingState) := H≤z.index
  let P (z : TrackingState) := ¬portableLiveRowGuard η n ((n:ℝ)^(-a)) z.index z.graph
  let Q := portableDegreeBad η n
  let S (z : TrackingState) := ¬portableBFLBeforeStrips η n M γ z.index z.graph
  let extra := lateDegreePortablePhysicalCap η n
  let C (i : ℕ) (Z : Graph) := (portableLiveRowGuard η n ((n:ℝ)^(-a)) i Z ∧ extra i Z) ∧
    wheelGuard n H R (lowerCommonM₀ n) ((n:ℝ)^(-a/4)) i Z
  have hUnion : trackingHit T ∅ G (fun z=>¬(portableLiveRowGuard η n ((n:ℝ)^(-a))
      z.index z.graph ∧ extra z.index z.graph)) H s≤trackingHit T ∅ G S H s+2*(n:ℝ)^(-q) := by
    refine (trackingHit_mono T ∅ G _ (fun z=>P z ∨ Q z) ?_ H s).trans
      ((trackingHit_competing_guards T ∅ G P Q H s).trans (add_le_add ?_ ?_))
    · intro z hz
      by_cases h : P z
      · exact Or.inl h
      · right
        have hL := Classical.not_not.mp h
        have hZ : ¬extra z.index z.graph := fun hh=>hz ⟨hL,hh⟩
        unfold extra lateDegreePortablePhysicalCap at hZ
        push Not at hZ
        exact hZ
    · exact (t4_trackingHit_stop_mono T ∅ G (fun z=>G z ∨ Q z) P H s (fun _=>Or.inl)).trans hRow
    · have he : (fun z=>G z ∨ P z)=(fun z=>P z ∨ G z) := by funext z; exact propext or_comm
      rw [he]
      exact hDeg
  have hC := hWheel extra _ hUnion
  have hImplies (i : ℕ) (Z : Graph) (h : C i Z) : lateDegreePortableGuard η a j n i Z := by
    have hL := h.1.1
    refine ⟨hL,?_,h.2⟩
    obtain ⟨hND,_,hGeo⟩ := complete_accepted_geometry hL.2.1
    intro v
    change ((degreeSite (degreePhysicalGraph n Z) v).card:ℝ)≤_
    rw [degree_physical_row_exact Z hND (fun e he=>(hGeo e he).1) (fun e he=>(hGeo e he).2)]
    exact h.1.2 v.val (mem_range.mpr v.isLt) hL.1
  have hMon := guarded_rank_pass_mono T H g C (lateDegreePortableGuard η a j n) hImplies
  have hCompC := actual_gate_probability_complement (actualRankLaw T) (actualRankGate T H g C)
  have hCompG := actual_gate_probability_complement (actualRankLaw T)
    (actualRankGate T H g (lateDegreePortableGuard η a j n))
  have hPr : prob (prefixLaw T H g)
      (fun w=>decide (¬traceGood (lateDegreePortableGuard η a j n) 0 g w)) =
        prob (actualRankLaw T) (fun r=>!actualRankGate T H g (lateDegreePortableGuard η a j n) r) := by
    rw [←rank_accepted_prefix_probability T H g (completeInitial_nodup n)]
    apply congrArg (prob (actualRankLaw T))
    funext r
    simp [actualRankGate]
  rw [hPr]
  linarith only [hMon,hCompC,hCompG,hC,hWerr]

#print axioms eventually_portable_terminal_guard_from_strips
end
end JSP960.TerminalDegreeAdaptive

module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostDeepRoot
public import BookPrivateCavitySameMStaticTrueDegreeGateHostMiddleWindow
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Filter Set JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal Topology
noncomputable section

def degreeGatePhysicalDeepCurvAbs (N d q : ℕ) (G : Graph) (s a : ℝ) : ℝ :=
  ∑ e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G),
  ∑ t∈liveProposals (physicalCompleteOffers N) G,
    |degreeGateNativeCurvDeep N d q G e t s a|

def degreeGatePhysicalNativeCurvAbs (N d : ℕ) (G : Graph) (s a : ℝ) : ℝ :=
  ∑ e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G),
  ∑ t∈liveProposals (physicalCompleteOffers N) G,
    |degreeGateDirectCurv (liveProposals (physicalCompleteOffers N) G) d e none s t a|

theorem degree_gate_physical_deep_abs_tendsto (N q : ℕ) (G : Graph)
    (s : ℝ) (hs : s∈Set.Icc 0 1) (a : ℝ≥0∞) [Fact (a≤1)] (base : Offer) :
    Tendsto (fun d=>degreeGatePhysicalDeepCurvAbs N d q G s a.toReal) atTop (𝓝 0) := by
  let X := (physicalCompleteGraph N).toFinset.filter (fun e=>e∈G)
  let T := liveProposals (physicalCompleteOffers N) G
  have h0 (e : Edge) (he : e∈X) (t : Offer) :
      Tendsto (fun d=>|degreeGateNativeCurvDeep N d q G e t s a.toReal|) atTop (𝓝 0) := by
    have hE := physicalCompleteGraph_labels N (List.mem_toFinset.mp (mem_filter.mp he).1)
    have he' : canonicalEdge e.1 e.2=e :=
      Prod.ext (min_eq_left hE.1.le) (max_eq_right hE.1.le)
    obtain ⟨F,hF,hB⟩ := degree_gate_native_curv_deep_uniform N q G e.1 e.2 (he'.symm ▸ (mem_filter.mp he).2) base t
    exact squeeze_zero (fun _=>abs_nonneg _) (fun d=>by simpa only [he'] using hB d a s hs) hF
  have hSum (e : Edge) (he : e∈X) : Tendsto
      (fun d=>∑ t∈T,|degreeGateNativeCurvDeep N d q G e t s a.toReal|) atTop (𝓝 0) := by
    have H := tendsto_finsetSum T (fun t _=>h0 e he t)
    simpa using H
  have H := tendsto_finsetSum X (fun e he=>hSum e he)
  simpa [degreeGatePhysicalDeepCurvAbs,X,T] using H

theorem degree_gate_physical_curv_abs_partition (N d q J : ℕ) (G : Graph) (s a : ℝ)
    (hDepth : q+J+1≤d) :
    degreeGatePhysicalNativeCurvAbs N d G s a ≤
      2*degreeGateNativeWindowAbs N d J G s a +
      2*degreeGateNativeLongMiddleAbs N d q J G s a +
      degreeGatePhysicalDeepCurvAbs N d q G s a := by
  have hStep : degreeGatePhysicalNativeCurvAbs N d G s a ≤
      degreeGatePhysicalShortCurvAbs N d J G s a +
      degreeGatePhysicalMiddleCurvAbs N d q J G s a +
      degreeGatePhysicalDeepCurvAbs N d q G s a := by
    unfold degreeGatePhysicalNativeCurvAbs degreeGatePhysicalShortCurvAbs
      degreeGatePhysicalMiddleCurvAbs degreeGatePhysicalDeepCurvAbs
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro e _
    rw [←sum_add_distrib,←sum_add_distrib]
    apply sum_le_sum
    intro t _
    rw [degree_gate_native_curv_three_sectors N d q J G e t s a hDepth]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  exact hStep.trans (add_le_add_left (add_le_add (degree_gate_physical_short_curv_window _ _ _ _ _ _)
    (degree_gate_physical_middle_curv_window _ _ _ _ _ _ _)) _)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

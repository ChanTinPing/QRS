module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostMiddleCurvature
public import BookPrivateCavitySameMStaticTrueDegreeGateRawTailUniform
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Filter Set JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal Topology
noncomputable section

def DegreeGateDeepMark (d q : ℕ) (z : DegreeGateHostMarkedObject) : Prop :=
  d-q ≤ max z.2.1.1.length z.2.1.2.length

def degreeGateNativeCurvDeep (N d q : ℕ) (G : Graph) (e : Edge) (t : Offer) (s a : ℝ) : ℝ :=
  2*((degreeGatePhysicalRootMarks N d G e t).map fun z =>
    if DegreeGateDeepMark d q (e,(z.1.1.1,z.2.1.1.1),t) then
      degreeGateNativeMarkedCoefficient N d G s a (e,(z.1.1.1,z.2.1.1.1),t) else 0).sum

theorem degree_gate_native_curv_deep_uniform (N q : ℕ) (G : Graph)
    (u v : ℕ) (he : canonicalEdge u v∈G) (base t : Offer) :
    ∃ E : ℕ→ℝ, Tendsto E atTop (𝓝 0) ∧
      ∀ (d : ℕ) (a : ℝ≥0∞) [Fact (a≤1)] (s : ℝ), s∈Set.Icc 0 1 →
        |degreeGateNativeCurvDeep N d q G (canonicalEdge u v) t s a.toReal| ≤ E d := by
  let T := liveProposals (physicalCompleteOffers N) G
  obtain ⟨E,hE,hTail⟩ := degree_gate_raw_deep_curvature_uniform G T (fun _ h=>(mem_filter.mp h).2)
    u v he base t q
  refine ⟨E,hE,?_⟩
  intro d a ha s hs
  have H := hTail d a s hs
  unfold degreeGateNativeCurvDeep
  have hEq :
      List.map (fun z =>
        if DegreeGateDeepMark d q (canonicalEdge u v,(z.1.1.1,z.2.1.1.1),t) then
          degreeGateNativeMarkedCoefficient N d G s a.toReal (canonicalEdge u v,(z.1.1.1,z.2.1.1.1),t)
        else 0) (degreeGatePhysicalRootMarks N d G (canonicalEdge u v) t) =
      List.map (fun z =>
        if d-q≤max z.1.1.1.length z.2.1.1.1.length then
          degreeGateMean (degreeGateDelta z.1 (degreeGateDelta z.2.1
            (degreeGateDirectPay T d (canonicalEdge u v) none s))) z.2.2 ∅ a.toReal
        else 0) (degreeGatePhysicalRootMarks N d G (canonicalEdge u v) t) := by
    apply List.map_congr_left
    intro z hz
    have H := degree_gate_physical_mark_coeff_exact N d G (canonicalEdge u v) t s a.toReal z hz
    dsimp only at H
    have hPred : DegreeGateDeepMark d q (canonicalEdge u v,(z.1.1.1,z.2.1.1.1),t) ↔ d-q ≤ max z.1.1.1.length z.2.1.1.1.length := Iff.rfl
    by_cases h : d-q ≤ max z.1.1.1.length z.2.1.1.1.length
    · rw [ite_eq_left (hPred.mpr h),ite_eq_left h,←H]
    · rw [ite_eq_right (h ∘ hPred.mp),ite_eq_right h]
  rw [hEq]
  exact H

theorem degree_gate_native_curv_three_sectors (N d q J : ℕ) (G : Graph) (e : Edge) (t : Offer)
    (s a : ℝ) (hDepth : q+J+1≤d) :
    degreeGateDirectCurv (liveProposals (physicalCompleteOffers N) G) d e none s t a =
      degreeGateNativeCurvShort N d J G e t s a +
      degreeGateNativeCurvMiddle N d q J G e t s a +
      degreeGateNativeCurvDeep N d q G e t s a := by
  rw [degree_gate_native_curvature_short_long]
  let P := degreeGatePhysicalRootMarks N d G e t
  let W := P.map fun z=>((e,(z.1.1.1,z.2.1.1.1),t):DegreeGateHostMarkedObject)
  let F := fun z=>degreeGateNativeMarkedCoefficient N d G s a z
  let Q := fun z=>J<degreeGateNativePositiveCount N d G z
  let M := DegreeGateMiddleMark N d q J G
  let D := DegreeGateDeepMark d q
  have hW : W.Nodup := degree_gate_physical_mark_objects_nodup N d G e t
  have hLong : degreeGateNativeCurvLong N d J G e t s a =
      2*∑ z∈W.toFinset, if Q z then F z else 0 := by
    rw [List.sum_toFinset _ hW]
    simp [degreeGateNativeCurvLong,W,P,F,Q,List.map_map,Function.comp_def]
  have hDeep : degreeGateNativeCurvDeep N d q G e t s a =
      2*∑ z∈W.toFinset, if D z then F z else 0 := by
    rw [List.sum_toFinset _ hW]
    simp [degreeGateNativeCurvDeep,W,P,F,D,List.map_map,Function.comp_def]
  have hMid : degreeGateNativeCurvMiddle N d q J G e t s a =
      2*∑ z∈W.toFinset, if M z then F z else 0 := by
    unfold degreeGateNativeCurvMiddle degreeGatePhysicalMiddleMarkObjects
    exact congrArg (fun r : ℝ=>2*r) (Finset.sum_filter ..)
  rw [hLong,hDeep,hMid,add_assoc,←mul_add,←sum_add_distrib]
  congr 2
  apply sum_congr rfl
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  let T := liveProposals (physicalCompleteOffers N) G
  let L := (degreeGatePhysicalTauRoster N d G e t).toList
  have hx' : x∈degreeGateTwoMarks L := hx
  have hData := degree_gate_two_marks_roster L (Finset.nodup_toList _) x.1 x.2.1 x.2.2 hx'
  have hM := (mem_filter.mp (Finset.mem_toList.mp hData.1)).2
  have hP := (mem_filter.mp (Finset.mem_toList.mp hData.2.1)).2
  have hC := (degree_gate_ancestor_count_window T d e none x.1 x.2.1).1
  have hM' : (x.1.1.1,t)=x.1.1 := Prod.ext rfl hM.symm
  have hP' : (x.2.1.1.1,t)=x.2.1.1 := Prod.ext rfl hP.symm
  have hCnt : max x.1.1.1.length x.2.1.1.1.length ≤
      degreeGateNativePositiveCount N d G (e,(x.1.1.1,x.2.1.1.1),t) := by
    unfold degreeGateNativePositiveCount
    simpa only [hM',hP'] using hC
  let z : DegreeGateHostMarkedObject := (e,(x.1.1.1,x.2.1.1.1),t)
  change (if Q z then F z else 0)=(if M z then F z else 0)+(if D z then F z else 0)
  have hEquiv : ¬D z ↔ q+z.2.1.1.length+1≤d ∧ q+z.2.1.2.length+1≤d := by
    unfold D DegreeGateDeepMark
    omega
  by_cases hD : D z
  · have hQ : Q z := by
      change d-q ≤ max x.1.1.1.length x.2.1.1.1.length at hD
      change J < degreeGateNativePositiveCount N d G (e,(x.1.1.1,x.2.1.1.1),t)
      omega
    have hn : ¬M z := by
      intro hm
      exact ((hEquiv.mpr hm.2) hD)
    simp [hQ,hD,hn]
  · by_cases hQ : Q z
    · have hM : M z := ⟨hQ,(hEquiv.mp hD).1,(hEquiv.mp hD).2⟩
      simp [hD,hQ,hM]
    · have hn : ¬M z := fun h=>hQ h.1
      simp [hD,hQ,hn]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import TrueFourCycleLongInjectiveFullZeroPositiveShortBank
public import TrueFourCycleSameMOrdinaryPhysicalGradient
public import TrueFourCycleSameMOrdinaryThickPrivateCalibration
public import BookPrivateCavitySameMStaticTrueDegreeGateHostShortRootBound
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Interval
noncomputable section

theorem longInjective_ordinary_gradient_exact (N : ℕ) (base : Offer) (G : Graph) (e : Edge) :
    ordinaryPhysicalGradient N base (ordinaryNominalCenter N) G e=
      offShortReleaseActualGradient N base G e := by
  unfold ordinaryPhysicalGradient ordinaryNominalCenter ordinaryPrivateGradient offShortReleaseActualGradient
  by_cases hL : e.1<N <;> by_cases hR : e.2<N <;> simp [hL,hR]

theorem longInjective_original_root_full_curv
    (N d : ℕ) (G : Graph) (e : Edge) (τ : Offer) (t b : ℝ) :
    degreeGateDirectCurv (liveProposals (physicalCompleteOffers N) G) d e none t τ b =
      2*∑ z∈longInjectiveOriginalRootMarkBank N d G e τ,
        degreeGateNativeMarkedCoefficient N d G t b z := by
  classical
  let P := degreeGatePhysicalRootMarks N d G e τ
  let W := P.map (fun z=>((e,(z.1.1.1,z.2.1.1.1),τ):DegreeGateHostMarkedObject))
  let F := degreeGateNativeMarkedCoefficient N d G t b
  unfold degreeGateDirectCurv
  rw [degree_gate_curv_marked]
  have hEq := List.map_congr_left (l:=P)
    (fun z hz=>degree_gate_physical_mark_coeff_exact N d G e τ t b z hz)
  have hP : (P.map (fun z=>F (e,(z.1.1.1,z.2.1.1.1),τ))).sum=(W.map F).sum := by
    simp only [W,List.map_map,Function.comp_def]
  have hN : W.Nodup := degree_gate_physical_mark_objects_nodup N d G e τ
  change 2*(P.map _).sum=2*∑ z∈W.toFinset,F z
  rw [hEq,hP,←List.sum_toFinset F hN]

/-- Historical ordinary debit uses the entire native curvature.
This equality inserts the four nonnested fullZero sectors beside
their exact complement, before any negative part is taken. -/
theorem longInjective_original_root_curv_debit_partition
    (N d L : ℕ) (G : Graph) (base : Offer) (e : Edge) (τ : Offer)
    (he : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G)) (b : ℝ) :
    let F := degreeGateNativeMarkedCoefficient N d G 1 b
    let O := longInjectiveOriginalRootMarkBank N d G e τ
    let A := longInjectiveOriginalFullZeroBank N d G base e τ he
    let S f := ∑ z∈longInjectiveZeroCellSet L A f,F z
    degreeGateDirectCurv (liveProposals (physicalCompleteOffers N) G) d e none 1 τ b =
      2*((∑ z∈O\A,F z)+S .positiveShort+S .positiveLong+S .emptyShort+S .emptyLong) := by
  classical
  intro F O A S
  have hA : A⊆O := fun z hz=>
    ((longInjective_original_fullZero_read N d G base e τ he z).mp hz).choose
  have hSum : (∑ z∈O\A,F z)+(∑ z∈A,F z)=∑ z∈O,F z := Finset.sum_sdiff hA
  have hS := longInjective_zero_four_cells_signed L A F
  rw [longInjective_original_root_full_curv N d G e τ 1 b]
  change 2*(∑ z∈O,F z)=_
  rw [←hSum,hS]
  unfold S
  ring
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

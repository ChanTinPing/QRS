module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostShortCurvature
public import BookPrivateCavitySameMStaticTrueDegreeGateDirectCurvature
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Filter Set JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal Topology
noncomputable section

def degreeGateNativeCurvShort (N d J : ℕ) (G : Graph) (e : Edge) (t : Offer) (s a : ℝ) : ℝ :=
  2*∑ z∈degreeGatePhysicalShortMarkObjects N d J G e t,degreeGateNativeMarkedCoefficient N d G s a z

def degreeGateNativeCurvLong (N d J : ℕ) (G : Graph) (e : Edge) (t : Offer) (s a : ℝ) : ℝ :=
  2*((degreeGatePhysicalRootMarks N d G e t).map fun z =>
    if J < degreeGateNativePositiveCount N d G (e,(z.1.1.1,z.2.1.1.1),t) then
      degreeGateNativeMarkedCoefficient N d G s a (e,(z.1.1.1,z.2.1.1.1),t) else 0).sum

theorem degree_gate_physical_mark_objects_nodup (N d : ℕ) (G : Graph) (e : Edge) (t : Offer) :
    ((degreeGatePhysicalRootMarks N d G e t).map fun z => ((e,(z.1.1.1,z.2.1.1.1),t):DegreeGateHostMarkedObject)).Nodup := by
  let L := (degreeGatePhysicalTauRoster N d G e t).toList
  let P := degreeGateTwoMarks L
  -- Explicit type of the lookup domain avoids any dependence on the tape index proof.
  change (P.map (fun z => ((e,(z.1.1.1,z.2.1.1.1),t):DegreeGateHostMarkedObject))).Nodup
  have hL := Finset.nodup_toList (degreeGatePhysicalTauRoster N d G e t)
  have hPairs := degree_gate_two_marks_pairs_nodup L hL
  have hN := degree_gate_two_marks_payload_nodup L hL
  apply hN.map_on
  intro x hx y hy hEq
  have hx' := degree_gate_two_marks_roster L hL x.1 x.2.1 x.2.2 hx
  have hy' := degree_gate_two_marks_roster L hL y.1 y.2.1 y.2.2 hy
  have hxM := (mem_filter.mp (mem_toList.mp hx'.1)).2
  have hxN := (mem_filter.mp (mem_toList.mp hx'.2.1)).2
  have hyM := (mem_filter.mp (mem_toList.mp hy'.1)).2
  have hyN := (mem_filter.mp (mem_toList.mp hy'.2.1)).2
  have hPair : (x.1,x.2.1)=(y.1,y.2.1) := by
    apply Prod.ext
    · exact Subtype.ext (Prod.ext (congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.1) hEq) (hxM.trans hyM.symm))
    · exact Subtype.ext (Prod.ext (congrArg (fun z : DegreeGateHostMarkedObject=>z.2.1.2) hEq) (hxN.trans hyN.symm))
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hy
  have hiL : i<P.length := (List.getElem?_eq_some_iff.mp hi).choose
  have hjL : j<P.length := (List.getElem?_eq_some_iff.mp hj).choose
  have hiM : i<(P.map fun z=>(z.1,z.2.1)).length := by simp [hiL]
  have hjM : j<(P.map fun z=>(z.1,z.2.1)).length := by simp [hjL]
  have hIdx : (⟨i,hiM⟩ : Fin (P.map fun z=>(z.1,z.2.1)).length)=⟨j,hjM⟩ := by
    apply List.nodup_iff_injective_getElem.mp hPairs
    simpa only [List.getElem_map, (List.getElem?_eq_some_iff.mp hi).choose_spec,
      (List.getElem?_eq_some_iff.mp hj).choose_spec] using hPair
  have hIdx' := congrArg Fin.val hIdx
  change i=j at hIdx'
  rw [hIdx',hj] at hi
  exact Option.some.inj hi.symm

theorem degree_gate_native_curvature_short_long (N d J : ℕ) (G : Graph) (e : Edge) (t : Offer)
    (s a : ℝ) :
    degreeGateDirectCurv (liveProposals (physicalCompleteOffers N) G) d e none s t a =
      degreeGateNativeCurvShort N d J G e t s a + degreeGateNativeCurvLong N d J G e t s a := by
  let P := degreeGatePhysicalRootMarks N d G e t
  let A := P.map fun z => ((e,(z.1.1.1,z.2.1.1.1),t):DegreeGateHostMarkedObject)
  let F := fun z=>degreeGateNativeMarkedCoefficient N d G s a z
  let c := fun z=>degreeGateNativePositiveCount N d G z
  unfold degreeGateDirectCurv
  rw [degree_gate_curv_marked]
  have hEq := List.map_congr_left (l:=P) (fun z hz=>degree_gate_physical_mark_coeff_exact N d G e t s a z hz)
  have hP : (P.map (fun z=>F (e,(z.1.1.1,z.2.1.1.1),t))).sum =
      (A.map F).sum := by simp [A,List.map_map,Function.comp_def]
  have hLong : degreeGateNativeCurvLong N d J G e t s a =
      2*(A.map (fun z => if J<c z then F z else 0)).sum := by
    simp [degreeGateNativeCurvLong,A,P,F,c,List.map_map,Function.comp_def]
  have hN : A.Nodup := degree_gate_physical_mark_objects_nodup N d G e t
  rw [hLong]
  change 2*((P.map _).sum) = _
  rw [hEq,hP,←List.sum_toFinset F hN,←List.sum_toFinset _ hN]
  have hShort : degreeGateNativeCurvShort N d J G e t s a = 2*∑ z∈A.toFinset, if c z≤J then F z else 0 := by
    unfold degreeGateNativeCurvShort degreeGatePhysicalShortMarkObjects
    exact congrArg (fun r : ℝ=>2*r) (Finset.sum_filter ..)
  rw [hShort,←mul_add,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro z _
  by_cases hz : c z≤J
  · simp [hz,not_lt_of_ge hz]
  · simp [hz,Nat.lt_of_not_ge hz]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

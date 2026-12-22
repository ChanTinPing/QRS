module

public import TrueFourCycleIndependentOffMarkedOrientation
public import BookPrivateCavitySameMStaticTrueDegreeGateHostNativeCoefficient
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_native_degree_delta_comm {I : Type*} [DecidableEq I]
    (Q : Finset I→ℝ) (x y : I) :
    degreeGateDelta x (degreeGateDelta y Q)=degreeGateDelta y (degreeGateDelta x Q) := by
  funext U
  simp only [degreeGateDelta]
  rw [Finset.insert_comm y x]
  ring

/-- Swap raw ordered marks, keeping the actual root, gate and dial. -/
def offNativeSwapMarks : Equiv.Perm DegreeGateHostMarkedObject where
  toFun z := (z.1,(z.2.1.2,z.2.1.1),z.2.2)
  invFun z := (z.1,(z.2.1.2,z.2.1.1),z.2.2)
  left_inv := by rintro ⟨e,⟨l,r⟩,t⟩; rfl
  right_inv := by rintro ⟨e,⟨l,r⟩,t⟩; rfl

theorem off_native_marked_coefficient_swap
    (N d : ℕ) (G : Graph) (s a : ℝ) (z : DegreeGateHostMarkedObject) :
    degreeGateNativeMarkedCoefficient N d G s a (offNativeSwapMarks z) =
      degreeGateNativeMarkedCoefficient N d G s a z := by
  rcases z with ⟨e,⟨l,r⟩,t⟩
  let T := liveProposals (physicalCompleteOffers N) G
  let U := degreeGateDirectRoster T d e none
  by_cases hl : (l,t)∈U <;> by_cases hr : (r,t)∈U
  · let I : ↥U := ⟨(l,t),hl⟩
    let J : ↥U := ⟨(r,t),hr⟩
    let A : Finset ↥U := univ.filter (fun q : ↥U => q.1.2=t)
    have hEq : (A.erase J).erase I=(A.erase I).erase J := by
      ext u
      simp only [Finset.mem_erase]
      tauto
    have hl' : (l,t)∈degreeGateDirectRoster (liveProposals (physicalCompleteOffers N) G) d e none := hl
    have hr' : (r,t)∈degreeGateDirectRoster (liveProposals (physicalCompleteOffers N) G) d e none := hr
    change degreeGateNativeMarkedCoefficient N d G s a (e,(r,l),t) =
      degreeGateNativeMarkedCoefficient N d G s a (e,(l,r),t)
    simp only [degreeGateNativeMarkedCoefficient,dite_eq_left hl',dite_eq_left hr']
    change degreeGateMean (degreeGateDelta J (degreeGateDelta I (degreeGateDirectPay T d e none s)))
      ((A.erase J).erase I).toList ∅ a =
      degreeGateMean (degreeGateDelta I (degreeGateDelta J (degreeGateDirectPay T d e none s)))
      ((A.erase I).erase J).toList ∅ a
    rw [hEq,off_native_degree_delta_comm _ J I]
  · simp [degreeGateNativeMarkedCoefficient,offNativeSwapMarks,U,T,hl,hr]
  · simp [degreeGateNativeMarkedCoefficient,offNativeSwapMarks,U,T,hl,hr]
  · simp [degreeGateNativeMarkedCoefficient,offNativeSwapMarks,U,T,hl,hr]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

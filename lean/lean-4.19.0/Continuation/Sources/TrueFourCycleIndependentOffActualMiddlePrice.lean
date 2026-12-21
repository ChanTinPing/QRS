module

public import TrueFourCycleIndependentOffPaidSectorStep
public import TrueFourCycleIndependentOffTrueCurvShortLedger
public import BookPrivateCavitySameMStaticTrueDegreeGateHostMiddleWindow
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set JSP960.TrueFourCycle JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal
noncomputable section

/-- Genuine middle curvature is the first nonzero component that can
be paid absolutely without any new signed-path estimate. It keeps
the original derivative orientation/factor and the true root roster. -/
theorem off_native_actual_middle_cost
    (N d q J L : ℕ) (G : Graph) (s h H ζ η : ℝ) (a : ℝ≥0∞) [Fact (a≤1)]
    (hs : s∈Set.Icc 0 1) (hh : 0<h) (hH : 0≤H)
    (hζ : 0≤ζ) (hη : 0≤η) (hHZ : H^2=1+ζ) (hLη : (L:ℝ)=h*(1+η))
    (hSmall : degreeGateNormHorizon h*(ζ+η+ζ*η)≤1)
    (hCal : DegreeGatePhysicalRowCal N q G a h H)
    (hRow : ∀ x y,((liveProposals (physicalCompleteOffers N) G).filter
      fun t=>canonicalEdge x y∈t.edges).card≤L)
    (K : Edge→ℝ) (D : ℝ) (hD : 0≤D)
    (hGrad : ∀ e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G),|K e|≤D) :
    let A := (physicalCompleteGraph N).toFinset.filter (fun e=>e∈G)
    let T := liveProposals (physicalCompleteOffers N) G
    |∑ e∈A,∑ t∈T,K e*degreeGateNativeCurvMiddle N d q J G e t s a.toReal| ≤
      D*(32*Real.exp 16*H*degreeGateModelQ h s*(N:ℝ)^2*(L:ℝ)*(1/2:ℝ)^J*(1+2*h)^8) := by
  intro A T
  have hP := degree_gate_physical_middle_curv_window N d q J G s a.toReal
  have hL := degree_gate_native_long_middle_abs N d q J L G s h H ζ η a
      hs hh hH hζ hη hHZ hLη hSmall hCal hRow
  have hPay : degreeGatePhysicalMiddleCurvAbs N d q J G s a.toReal ≤
      32*Real.exp 16*H*degreeGateModelQ h s*(N:ℝ)^2*(L:ℝ)*(1/2:ℝ)^J*(1+2*h)^8 :=
    hP.trans ((mul_le_mul_of_nonneg_left hL (by norm_num)).trans_eq (by ring))
  have hPair := off_paid_sector_gradient_pairing A T K
    (fun t e=>degreeGateNativeCurvMiddle N d q J G e t s a.toReal)
    D (degreeGatePhysicalMiddleCurvAbs N d q J G s a.toReal) hD hGrad (by
      unfold degreeGatePhysicalMiddleCurvAbs
      change (∑ t∈T,∑ e∈A,|degreeGateNativeCurvMiddle N d q J G e t s a.toReal|)≤_
      rw [Finset.sum_comm])
  have hEq : (∑ e∈A,∑ t∈T,K e*degreeGateNativeCurvMiddle N d q J G e t s a.toReal) =
      ∑ t∈T,∑ e∈A,K e*degreeGateNativeCurvMiddle N d q J G e t s a.toReal := Finset.sum_comm
  rw [hEq]
  exact hPair.trans (mul_le_mul_of_nonneg_left hPay hD)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import BookPrivateCavitySameMStaticTrueDegreeGateMixAverage
public import BookPrivateCavitySameMStaticTrueDegreeGateBitAverage
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Exact finite physical synchronous gate polynomial = probability of
the independent type-atom private occurrence tape. -/
theorem degree_gate_sync_pay_eq_private_tape (u v : ℕ) (s0 : Offer) (T : Finset Offer) (d : ℕ)
    (τ : Offer) (a : ℝ≥0∞) [ha : Fact (a≤1)] :
    let K := degreeGateEdgeCatalog T
    let e := canonicalEdge u v
    degreeGateSyncPay (degreeGateCoverStart u v s0) T (0,1) (fun _=>true) τ d a.toReal =
      ((K.gatedTapeLaw (degreeGateFixedTypeClock τ a) d e none) {x | K.gatedSurvives d e none 1 x}).toReal := by
  intro K e
  let c := degreeGateLayers T (degreeGateCoverStart u v s0) d
  let q (S : Finset Offer) :=
    degreeGateRankMass c.roster (degreeGateFiltered c.graph S).toFinset (0,1) (fun _=>true)
  have h := degree_gate_actual_private_mix_average u v s0 T d τ a
  dsimp only at h
  rw [h]
  exact (degree_gate_actual_bit_average c τ a ha.out q).symm
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

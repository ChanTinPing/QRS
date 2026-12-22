module

public import TrueFourCycleIndependentOffShortActualRelaxationPartition
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TrueFourCycle JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem off_short_strict_cone_common_prefix
    (P W V : DegreeGateWord) (τ : Offer) :
    DegreeGateStrictCone (P++W,τ) (P++V) ↔ DegreeGateStrictCone (W,τ) V := by
  constructor
  · rintro ⟨j,Q,hQ⟩
    refine ⟨j,Q,?_⟩
    apply List.append_cancel_left (as:=P)
    simpa only [List.append_assoc] using hQ
  · rintro ⟨j,Q,hQ⟩
    refine ⟨j,Q,?_⟩
    rw [List.append_assoc] at hQ
    simp only [List.append_assoc,hQ]

theorem off_short_true_nonnested_common_prefix
    (P W V : DegreeGateWord) (τ : Offer) :
    offShortTrueNonnested τ (P++W) (P++V) ↔ offShortTrueNonnested τ W V := by
  have hEq : (P++W,τ)=(P++V,τ) ↔ (W,τ)=(V,τ) := by
    constructor
    · intro h
      exact Prod.ext (List.append_cancel_left (congrArg Prod.fst h)) rfl
    · intro h
      exact Prod.ext (congrArg (List.append P) (congrArg Prod.fst h)) rfl
  have hEq' : (P++V,τ)=(P++W,τ) ↔ (V,τ)=(W,τ) := by
    simpa only [eq_comm] using hEq
  unfold offShortTrueNonnested DegreeGateClockCone
  rw [hEq,hEq',off_short_strict_cone_common_prefix,off_short_strict_cone_common_prefix]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import BookPrivateCavitySameMStaticRootPhysical
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def physicalCenteredC4Ratio (A : V→V→Bool) : ℝ :=
  signedC4 (centeredAdjacency A (observedDensity A))/centeredC4Capacity A

noncomputable def physicalC4BridgeScale (A : V→V→Bool) : ℝ :=
  4*((Fintype.card V:ℝ)-3)*centeredC4Capacity A

noncomputable def physicalC4BridgeBias (A : V→V→Bool) : ℝ :=
  physicalFullColor A-4*((Fintype.card V:ℝ)-3)*
    signedC4 (centeredAdjacency A (observedDensity A))

theorem physical_C4_two_error (A : V→V→Bool)
    (hScale : 0<physicalC4BridgeScale A) :
    |physicalCenteredC4Ratio A-2|≤
      (|physicalFullColor A-2*physicalC4BridgeScale A|+|physicalC4BridgeBias A|)/
        physicalC4BridgeScale A := by
  have hc : centeredC4Capacity A≠0 := by
    intro hh
    simp [physicalC4BridgeScale,hh] at hScale
  apply (le_div_iff₀ hScale).mpr
  rw [←abs_of_pos hScale,←abs_mul]
  have hEq : (physicalCenteredC4Ratio A-2)*physicalC4BridgeScale A=
        (physicalFullColor A-2*physicalC4BridgeScale A)-physicalC4BridgeBias A := by
    unfold physicalCenteredC4Ratio physicalC4BridgeScale physicalC4BridgeBias
    field_simp [hc]
    ring
  rw [hEq]
  simpa only [abs_neg,sub_eq_add_neg,abs_of_pos hScale] using
    abs_add_le (physicalFullColor A-2*physicalC4BridgeScale A) (-physicalC4BridgeBias A)

end JSP960.BookPrivateCavity.SameM

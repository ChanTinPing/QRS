module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldSigmaSupport
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Reindex the *actual native coefficient* without dropping any
orientation or old-tip multiplicity. In each fibre the native
coefficient is still evaluated on its original marked object; the
only seed read is the stopped physical one, not an independent copy. -/
theorem off_short_old_actual_grouped_coefficient
    (N u d : ℕ) (G : Graph) (shared : Bool) (dial : ℝ)
    (A : Finset DegreeGateHostMarkedObject)
    (wheel : DegreeGateHostMarkedObject → Fin (u+1) → Fin N)
    (pivot : DegreeGateHostMarkedObject → Fin 3)
    (hWheel : ∀ z∈A,wheel z∈offShortAliasFixedLiveWheelBank N u shared)
    (hSeed : ∀ z∈A,offShortAliasFixedSeed N u shared (wheel z)⊆G.toFinset) :
    (∑ z∈A,|degreeGateNativeMarkedCoefficient N d G 1 dial z|) =
    ∑ q∈offShortAliasFixedLiveWheelBank N u shared,
      hostSeedIndicator (offShortAliasFixedSeed N u shared q) G *
        (∑ j : Fin 3, ∑ z∈(A.filter (fun z=>wheel z=q)).filter (fun z=>pivot z=j),
          |degreeGateNativeMarkedCoefficient N d G 1 dial z|) := by
  classical
  let K := offShortAliasFixedLiveWheelBank N u shared
  let F (z : DegreeGateHostMarkedObject) := |degreeGateNativeMarkedCoefficient N d G 1 dial z|
  have hCols (q : Fin (u+1)→Fin N) :
      (∑ j : Fin 3, ∑ z∈(A.filter (fun z=>wheel z=q)).filter (fun z=>pivot z=j),F z) =
      ∑ z∈A.filter (fun z=>wheel z=q),F z := by
    exact Finset.sum_fiberwise_of_maps_to
      (fun z _=>Finset.mem_univ (pivot z)) F
  have hWheelSum :
      (∑ q∈K,∑ z∈A.filter (fun z=>wheel z=q),F z)=∑ z∈A,F z :=
    Finset.sum_fiberwise_of_maps_to hWheel F
  rw [←hWheelSum]
  apply Finset.sum_congr rfl
  intro q _
  change _=hostSeedIndicator (offShortAliasFixedSeed N u shared q) G * _
  rw [hCols q]
  by_cases hF : (A.filter (fun z=>wheel z=q)).Nonempty
  · obtain ⟨z,hz⟩ := hF
    obtain ⟨hA,hEq⟩ := Finset.mem_filter.mp hz
    have hLive : offShortAliasFixedSeed N u shared q⊆G.toFinset := hEq ▸ hSeed z hA
    have hHost : ∀ e ∈ offShortAliasFixedSeed N u shared q, e ∈ G :=
      fun _ he => List.mem_toFinset.mp (hLive he)
    rw [hostSeedIndicator,if_pos hHost,one_mul]
  · have hE := Finset.not_nonempty_iff_eq_empty.mp hF
    rw [hE,Finset.sum_empty,mul_zero]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

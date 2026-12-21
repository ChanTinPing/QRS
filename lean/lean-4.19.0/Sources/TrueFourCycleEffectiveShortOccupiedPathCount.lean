module

public import TrueFourCycleEffectiveShortOccupiedPathChart
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Set Finset
open JSP960.BookJointSurvival JSP960.BookPrivateCavity JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section

instance (g : Graph) (r : ℕ) (D : ℝ) : Fintype (effectivePhysicalClosedPath g r D) := by
  unfold effectivePhysicalClosedPath
  infer_instance

theorem effective_physical_closed_path_count_le_closed_wheels (N r : ℕ) (g : Graph) (D : ℝ)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (hBound : ∀ e∈g.toFinset,e.2<N) :
    (Fintype.card (effectivePhysicalClosedPath g r D):ℝ)≤effectiveCountOccupiedWheels N r g := by
  let A := (univ : Finset (effectiveWheelRoster N r)).filter
    (fun x=>∀ e∈effectiveWheelRosterEdges x,e∈g)
  let f := effectivePhysicalClosedPathWheel N r g D hSort hBound
  let w : effectivePhysicalClosedPath g r D → A :=
    fun x=>⟨f x,Finset.mem_filter.mpr ⟨mem_univ _,effective_physical_closed_path_wheel_live N r g D hSort hBound x⟩⟩
  have hw : Function.Injective w := fun _ _ he=>
    effective_physical_closed_path_wheel_injective N r g D hSort hBound (congrArg Subtype.val he)
  have hc := Fintype.card_le_of_injective w hw
  have hA : (Fintype.card A:ℝ)=effectiveCountOccupiedWheels N r g := by
    rw [Fintype.card_coe]
    unfold effectiveCountOccupiedWheels hostSeedIndicator
    rw [←Finset.sum_boole]
  rw [←hA]
  exact_mod_cast hc

#print axioms effective_physical_closed_path_count_le_closed_wheels
end
end JSP960.TrueFourCycle


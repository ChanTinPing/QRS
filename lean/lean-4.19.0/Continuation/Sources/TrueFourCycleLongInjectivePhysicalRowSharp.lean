module

public import TrueFourCycleLongInjectivePhysicalRowCount
public import TrueFourCycleLongInjectiveSharpStripe
public import TrueFourCycleEffectivePhysicalLinkRows
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival.Timeline
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem longInjective_physical_link_sharp_accepted_rows (N : ℕ) (hN : 12≤N)
    (z : TrackingState) (hi : z.index≤sharedBFLH N) (hz : physicalCompleteStateOK N z)
    (hS : longInjectiveStripe N z) (u : GraphVertex z.graph) :
    let K := effectivePhysicalLink z.graph u (sharedBFLD N z.index)
    (∀ i,|(∑ j,K i j)-1|≤longInjectiveDelta N z.index) ∧
      ∀ j,|(∑ i,K i j)-1|≤longInjectiveDelta N z.index := by
  intro K
  let h := sharedBFLD N z.index
  have hp := longInjective_density_pos hN hi
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hh : 0<h := by
    dsimp [h,sharedBFLD]
    positivity
  have H := longInjective_actual_live_row hN z hi hz hS
  have hSort : ∀ e∈z.graph.toFinset,e.1<e.2 :=
    fun e he=>(H.2.2.2.1 e (List.mem_toFinset.mp he)).1
  have hBound : ∀ e∈z.graph.toFinset,e.2<N :=
    fun e he=>(H.2.2.2.1 e (List.mem_toFinset.mp he)).2
  let E := longInjective_neighbour_spoke z.graph u hSort
  have hR (i : effectivePhysicalSpoke z.graph u) :
      |(∑ j,K i j)-1|≤longInjectiveDelta N z.index := by
    obtain ⟨x,rfl⟩ := E.surjective i
    change |(∑ j,effectivePhysicalLink z.graph u h (E x) j)-1|≤_
    rw [longInjective_physical_link_row_exact N z.graph u hSort hBound h x]
    have hh' := H.2.2.2.2 (edge u.val x.val) x.property.2
    rw [←incidence_live_eq_tracking,incidence_eq_edgeHitChoices] at hh'
    rw [←div_eq_mul_inv,div_sub_one hh.ne',abs_div,abs_of_pos hh]
    exact (div_le_iff₀ hh).mpr hh'
  refine ⟨hR,fun j=>?_⟩
  change |(∑ i,effectivePhysicalLink z.graph u h i j)-1|≤_
  simp_rw [fun i=>effective_physical_link_symmetric z.graph u h i j]
  exact hR j

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

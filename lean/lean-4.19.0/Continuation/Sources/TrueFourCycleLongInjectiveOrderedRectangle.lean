module

public import TrueFourCycleIndependentOffShortActualOrderedCalibration
public import TrueFourCycleIndependentOffShortActualOrientationRawEquiv
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- These are the same actual admitted two-mark objects as the short
construction. k+1 is the positive shared prefix; no root fork is
represented here. J is total retained positive size, not arm width L. -/
def longInjectiveOrderedCell
    (N d k B L J a b : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2) : Finset DegreeGateHostMarkedObject :=
  if L<a ∨ L<b then offShortActualOrderedLengthCell N d k B J J a b G base τ e hSort
  else ∅

/-- Widths above the prescribed actual arm lengths produce identical
ordered cells. In particular no old or fresh repeated label is added by
using a wide window. -/
theorem longInjective_actual_ordered_width_eq
    (N d k B U V J a b : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (haU : a≤U) (hbU : b≤U) (haV : a≤V) (hbV : b≤V) :
    offShortActualOrderedLengthCell N d k B U J a b G base τ e hSort =
      offShortActualOrderedLengthCell N d k B V J a b G base τ e hSort := by
  have move (L L' : ℕ) (ha : a≤L') (hb : b≤L') :
      offShortActualOrderedLengthCell N d k B L J a b G base τ e hSort ⊆
        offShortActualOrderedLengthCell N d k B L' J a b G base τ e hSort := by
    intro z hZ
    obtain ⟨hz,hW,hV⟩ := Finset.mem_filter.mp hZ
    obtain ⟨hRoot,hType,hAdmit,hWin,hNN,hZero⟩ :=
      off_short_literal_ordered_union_read N d k B L J G base τ e hSort he z hz
    have hWin' : OffShortInjectiveNativeWindow B L' J k z.2.1.1 z.2.1.2 := by
      unfold OffShortInjectiveNativeWindow at *
      exact ⟨hWin.1,by omega,by omega,hWin.2.2.2⟩
    have hNe := off_short_actual_zero_table_nondiagnonal N d k G base τ e hSort _ _ hZero
    have hp := off_short_ordered_admitted_is_literal_or_swap N d k B L' J G base τ e hSort
      z.2.1.1 z.2.1.2 he hAdmit hWin' hNe hNN hZero
    have hZeq : (e.val,(z.2.1.1,z.2.1.2),τ)=z := by
      exact Prod.ext hRoot.symm (Prod.ext (Prod.eta _) hType.symm)
    rw [hZeq] at hp
    exact Finset.mem_filter.mpr ⟨hp,hW,hV⟩
  exact Finset.Subset.antisymm (move U V haV hbV) (move V U haU hbU)

theorem longInjective_actual_ordered_short_empty
    (N d k B L J a b : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (hout : L<a ∨ L<b) :
    offShortActualOrderedLengthCell N d k B L J a b G base τ e hSort=∅ := by
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro z hz
  obtain ⟨hz,hW,hV⟩ := Finset.mem_filter.mp hz
  have hWin := (off_short_literal_ordered_union_read N d k B L J G base τ e hSort he z hz).2.2.2.1
  unfold OffShortInjectiveNativeWindow at hWin
  have hW' := hWin.2.1
  have hV' := hWin.2.2.1
  omega

/-- The partition is on the original finite signed weight, not only
its homogeneous approximation. Ordered carrier: do not double again. -/
theorem longInjective_actual_ordered_rectangle_sum
    (N d k B L J a b : ℕ) (G : Graph) (base τ : Offer) (e : CutEdge G)
    (hSort : ∀ f : CutEdge G,f.val.1≤f.val.2)
    (he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G))
    (haJ : a≤J) (hbJ : b≤J) (F : DegreeGateHostMarkedObject→ℝ) :
    (∑ z∈offShortActualOrderedLengthCell N d k B J J a b G base τ e hSort,F z) =
      (∑ z∈offShortActualOrderedLengthCell N d k B L J a b G base τ e hSort,F z) +
      ∑ z∈longInjectiveOrderedCell N d k B L J a b G base τ e hSort,F z := by
  by_cases hout : L<a ∨ L<b
  · rw [longInjective_actual_ordered_short_empty N d k B L J a b G base τ e hSort he hout]
    simp [longInjectiveOrderedCell,hout]
  · rw [longInjective_actual_ordered_width_eq N d k B J L J a b G base τ e hSort he
      haJ hbJ (by omega) (by omega)]
    simp [longInjectiveOrderedCell,hout]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

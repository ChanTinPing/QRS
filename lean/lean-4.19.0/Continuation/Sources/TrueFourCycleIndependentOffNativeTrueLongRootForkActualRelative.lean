module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkReadbackClean
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set Filter MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical ENNReal BigOperators
noncomputable section

theorem off_native_true_long_root_actual_atom_clean
    (N d L a b : ℕ) (G : Graph) (base : Offer) (hG : G.Sublist (physicalCompleteGraph N))
    (r : DegreeGateHostMarkedObject) (hr : r∈offNativeTrueLongRootForkRoster N d L a b G base) :
    OffNativeRawAtomClean (liveProposals (physicalCompleteOffers N) G) d r := by
  have hLong : L<a ∨ L<b := by
    by_contra h
    simp [offNativeTrueLongRootForkRoster,h] at hr
  have hR : r∈offShortTrueRootForkRoster N d (max a b) a b G base := by
    simpa only [offNativeTrueLongRootForkRoster,ite_eq_left hLong,offNativeTrueRootForkAnyLength] using hr
  obtain ⟨x,s,y,z,A,B,_,hRoot,hTraceA,hTraceB,hA,hB,hEndA,hEndB,hND,hFace,_,_,_⟩ :=
    off_native_root_fork_readback_nodup N d (max a b) a b G base hG r hR
  obtain ⟨_,_,_,_,hNe,hDirectA,hDirectB,_⟩ :=
    off_short_true_root_fork_roster_literal N d (max a b) a b G base r hR
  have hMin : 2≤A.length+B.length :=
    off_short_true_root_fork_actual_min_length (liveProposals (physicalCompleteOffers N) G) d x s y z r.2.2
      A B _ _ hTraceA hTraceB hEndA hEndB hFace (hRoot ▸ hDirectA) (hRoot ▸ hDirectB) hNe
  have hyz : y≠z := by
    intro h
    subst z
    have H := faceVerts_card r.2.2
    rw [hFace] at H
    rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self y)] at H
    have hCard : ({x,y} : Finset ℕ).card≤2 := by
      exact (Finset.card_insert_le _ _).trans (by simp)
    omega
  rcases r with ⟨root,⟨V,W⟩,τ⟩
  have hEq : root=edge x s := hRoot.symm
  subst root
  exact off_native_true_root_clean_atom_inputs _ d x s y z A B V W τ hTraceA hTraceB
    (List.nodup_cons.mp hND).2 (List.nodup_cons.mp hND).1 hMin hEndA hEndB hyz hFace hNe hDirectA hDirectB

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldAbsoluteTail
public import TrueFourCycleIndependentOffShortSoleAliasSharedMarkAtlas
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Native fresh short rectangle; no overlap with the old marked
tip chart even though their positive wheel/σ geometry is identical.
The long complement must use max(a,b)>L, not a total truncation. -/
def offShortActualFreshSelected (N d k a b L B : ℕ) (G : Graph) (base : Offer)
    (shared : Bool) : Finset DegreeGateHostMarkedObject :=
  let J := offShortReleaseCutoff L N
  let A := degreeGateNativeMarkedSector N d (k+1+a) (k+1+b) (k+1) G
  (A.attach.filter (fun z=>
    B≤k ∧ a≤L ∧ b≤L ∧ k+1+a+b≤J ∧
    offNativeSelectedMarkedSector N d (k+1+a) (k+1+b) (k+1) (2*L+1) G base z=.returnShort ∧
    decide ((z.val.2.1.1[k]?).map Prod.snd=(z.val.2.1.2[k]?).map Prod.snd)=shared)).map
    ⟨Subtype.val,Subtype.val_injective⟩

theorem off_short_actual_old_fresh_selected_disjoint
    (N d k a b L B : ℕ) (G : Graph) (base : Offer) (shared : Bool) :
    Disjoint (offShortActualOldSelected N d k a b L B G base shared)
      (offShortActualFreshSelected N d k a b L B G base shared) := by
  apply Finset.disjoint_left.mpr
  intro z ho hf
  obtain ⟨hZ,_,_,_,_,hOld,_⟩ :=
    off_short_old_actual_selected_mem N d k a b L B G base shared z ho
  obtain ⟨w,hw,hEq⟩ := Finset.mem_map.mp hf
  have hw' : w.val=z := hEq
  have hSubtype : w=⟨z,hZ⟩ := Subtype.ext hw'
  have hFresh := (Finset.mem_filter.mp hw).2.2.2.2.2.1
  rw [hSubtype] at hFresh
  have hContra := hOld.symm.trans hFresh
  cases hContra

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

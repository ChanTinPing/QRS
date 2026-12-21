module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldLiteralSharedExclusions
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Native oriented old cell. The shared-exit bit compares literal
exit edges at index k (σ), not unordered physical label sets. -/
def offShortActualOldSelected (N d k a b L B : ℕ) (G : Graph) (base : Offer)
    (shared : Bool) : Finset DegreeGateHostMarkedObject :=
  let J := offShortReleaseCutoff L N
  let A := degreeGateNativeMarkedSector N d (k+1+a) (k+1+b) (k+1) G
  (A.attach.filter (fun z=>
    B≤k ∧ a≤L ∧ b≤L ∧ k+1+a+b≤J ∧
    offNativeSelectedMarkedSector N d (k+1+a) (k+1+b) (k+1) (2*L+1) G base z=.returnOld ∧
    decide ((z.val.2.1.1[k]?).map Prod.snd=(z.val.2.1.2[k]?).map Prod.snd)=shared)).map
    ⟨Subtype.val,Subtype.val_injective⟩

theorem off_short_old_actual_selected_mem
    (N d k a b L B : ℕ) (G : Graph) (base : Offer) (shared : Bool)
    (z : DegreeGateHostMarkedObject)
    (hz : z∈offShortActualOldSelected N d k a b L B G base shared) :
    ∃ hz' : z∈degreeGateNativeMarkedSector N d (k+1+a) (k+1+b) (k+1) G,
      B≤k ∧ a≤L ∧ b≤L ∧ k+1+a+b≤offShortReleaseCutoff L N ∧
      offNativeSelectedMarkedSector N d (k+1+a) (k+1+b) (k+1) (2*L+1) G base
        ⟨z,hz'⟩=.returnOld ∧
      decide ((z.2.1.1[k]?).map Prod.snd=(z.2.1.2[k]?).map Prod.snd)=shared := by
  obtain ⟨t,ht,he⟩ := Finset.mem_map.mp hz
  change t.val=z at he
  subst z
  exact ⟨t.property,(Finset.mem_filter.mp ht).2⟩

/-- Unconditional exact old selector terms already satisfy all
length, orientation and original-sector clauses in hGeom;
only the explicit live wheel decoder remains to be inserted. -/
theorem off_short_old_actual_selected_card_guard
    (N d k a b L B : ℕ) (G : Graph) (base : Offer) (shared : Bool)
    (z : DegreeGateHostMarkedObject)
    (hz : z∈offShortActualOldSelected N d k a b L B G base shared) :
    k+(1+a+b)≤offShortReleaseCutoff L N ∧
      z∈degreeGateNativeMarkedSector N d (k+1+a) (k+1+b) (k+1) G ∧
      z.1∈G.toFinset := by
  obtain ⟨hZ,_,_,_,hK,_,_⟩ := off_short_old_actual_selected_mem N d k a b L B G base shared z hz
  refine ⟨by omega,hZ,?_⟩
  obtain ⟨e,he,hR⟩ := Finset.mem_biUnion.mp hZ
  obtain ⟨_,_,hE⟩ := Finset.mem_image.mp hR
  have h : e=z.1 := congrArg Prod.fst hE
  exact List.mem_toFinset.mpr (h ▸ (Finset.mem_filter.mp he).2)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import TrueFourCycleLongInjectiveTrunkOldLabels
public import Mathlib.Data.Finset.Card
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle
open scoped Classical
noncomputable section

theorem longInjective_fresh_labels_iff_card {V : Type*} [DecidableEq V]
    (F : Finset V) (W : List V) :
    (W.Nodup ∧ ∀ v∈W,v∉F) ↔ (F∪W.toFinset).card=F.card+W.length := by
  constructor
  · rintro ⟨hN,hOld⟩
    have hD : Disjoint F W.toFinset :=
      disjoint_left.mpr (fun v hv hV=>hOld v (List.mem_toFinset.mp hV) hv)
    rw [card_union_of_disjoint hD,List.toFinset_card_of_nodup hN]
  · intro H
    have hTo := List.toFinset_card_le W
    have hUn := card_union_le F W.toFinset
    have hEq : W.toFinset.card=W.length := by omega
    have hN : W.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp hEq
    refine ⟨hN,fun v hv hV=>?_⟩
    have hh : 0<(F∩W.toFinset).card :=
      card_pos.mpr ⟨v,mem_inter.mpr ⟨hV,List.mem_toFinset.mpr hv⟩⟩
    have hAdd := card_union_add_card_inter F W.toFinset
    omega

/-- Include the final common birth in the forward list but in the
initial triangle on the backward side. Freshness in the two
directions is then equivalent by the exact same physical support. -/
theorem longInjective_trunk_fresh_direction {V : Type*} [DecidableEq V]
    (root last : Finset V) (fw bw : List V)
    (hRoot : root.card=2) (hLast : last.card=3) (hLen : fw.length=bw.length+1)
    (hSame : root∪fw.toFinset=last∪bw.toFinset) :
    (fw.Nodup ∧ ∀ v∈fw,v∉root) ↔ (bw.Nodup ∧ ∀ v∈bw,v∉last) := by
  rw [longInjective_fresh_labels_iff_card,longInjective_fresh_labels_iff_card,
    hSame,hRoot,hLast,hLen]
  omega

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

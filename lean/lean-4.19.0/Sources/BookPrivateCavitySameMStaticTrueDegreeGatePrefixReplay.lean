module

public import BookPrivateCavitySameMStaticTrueDegreeGateBranchWords
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

abbrev degreeGatePrependResource (H : DegreeGateWord) : DegreeGateWord→DegreeGateWord :=
  fun z=> H++z

abbrev degreeGatePrependCandidate (H : DegreeGateWord) :
    DegreeGateWord×Offer→DegreeGateWord×Offer := fun z=>(H++z.1,z.2)

theorem degree_gate_resource_prepend_injective (H : DegreeGateWord) :
    Function.Injective (degreeGatePrependResource H) := fun _ _ h=>List.append_cancel_left h

theorem degree_gate_wordstep_prepend (e : Edge) (H : DegreeGateWord)
    (q : DegreeGateWord×Offer) (W : Finset DegreeGateWord) :
    degreeGateWordStep e (W.image (degreeGatePrependResource H)) (degreeGatePrependCandidate H q) =
      (degreeGateWordStep (degreeGateWordEnd e H) W q).image (degreeGatePrependResource H) := by
  let f := degreeGatePrependResource H
  let E := degreeGateOfferWordProfile (degreeGateWordEnd e H) q.1 q.2
  have hi : Set.InjOn f (Set.univ : Set DegreeGateWord) :=
    (degree_gate_resource_prepend_injective H).injOn
  have hE : E⊆(W∪E) := subset_union_right
  have hW : W⊆(W∪E) := subset_union_left
  have hInj : Set.InjOn f (↑(W∪E):Set DegreeGateWord) :=
    hi.mono (Set.subset_univ _)
  have hSub := degree_gate_image_subset_iff hInj hE hW
  have hDif := degree_gate_image_sdiff hInj hW hE
  unfold degreeGateWordStep
  change (if degreeGateOfferWordProfile e (H++q.1) q.2⊆W.image f then
    W.image f\degreeGateOfferWordProfile e (H++q.1) q.2 else W.image f) =
    (if E⊆W then W\E else W).image f
  rw [degree_gate_profile_prefix_transport e H q.1 q.2]
  change (if E.image f⊆W.image f then W.image f\E.image f else W.image f) = _
  by_cases h : E⊆W
  · rw [ite_eq_left (hSub.mpr h),ite_eq_left h,hDif]
  · rw [ite_eq_right (fun hh=>h (hSub.mp hh)),ite_eq_right h]

theorem degree_gate_wordscan_prepend (e : Edge) (H : DegreeGateWord)
    (A : List (DegreeGateWord×Offer)) (W : Finset DegreeGateWord) :
    degreeGateWordScan e (A.map (degreeGatePrependCandidate H))
      (W.image (degreeGatePrependResource H)) =
      (degreeGateWordScan (degreeGateWordEnd e H) A W).image (degreeGatePrependResource H) := by
  induction A generalizing W with
  | nil => rfl
  | cons t A ih =>
    change degreeGateWordScan e (A.map (degreeGatePrependCandidate H))
      (degreeGateWordStep e (W.image (degreeGatePrependResource H)) (degreeGatePrependCandidate H t)) = _
    rw [degree_gate_wordstep_prepend,ih]
    rfl

theorem degree_gate_child_prepend_survival (e : Edge) (H : DegreeGateWord)
    (A : List (DegreeGateWord×Offer)) (W : Finset DegreeGateWord) :
    H∈degreeGateWordScan e (A.map (degreeGatePrependCandidate H))
        (W.image (degreeGatePrependResource H)) ↔
      []∈degreeGateWordScan (degreeGateWordEnd e H) A W := by
  rw [degree_gate_wordscan_prepend]
  constructor
  · intro h
    obtain ⟨z,hz,hEq⟩ := mem_image.mp h
    have hZ : z=[] := degree_gate_resource_prepend_injective H (hEq.trans (List.append_nil H).symm)
    exact hZ ▸ hz
  · intro h
    exact mem_image.mpr ⟨[],h,List.append_nil H⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

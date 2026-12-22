module

public import TrueFourCycleNonincidentWordDecoder
public import TrueFourCycleNonincidentFiniteRoster
@[expose] public section

namespace JSP960.TrueFourCycle

/-- Information paid as old-position rail plus two separate label rails.
Using a natural index in this helper is independent of the finite bounds
on the three rails, which are provided by the linked encounter count. -/
def expandOldFreshLabels : List Bool → List ℕ → List ℕ → List (Sum ℕ ℕ)
  | [],_,_ => []
  | false::m, o, x::xs => .inr x :: expandOldFreshLabels m o xs
  | true::m, x::xs, n => .inl x :: expandOldFreshLabels m xs n
  | _,_,_ => []

def isOldDigit : Sum ℕ ℕ → Bool
  | .inl _ => true
  | .inr _ => false
def asOldDigit : Sum ℕ ℕ → Option ℕ
  | .inl x => some x
  | .inr _ => none
def asFreshDigit : Sum ℕ ℕ → Option ℕ
  | .inl _ => none
  | .inr x => some x

theorem expand_old_fresh_labels_roundtrip (x : List (Sum ℕ ℕ)) :
    expandOldFreshLabels (x.map isOldDigit) (x.filterMap asOldDigit)
      (x.filterMap asFreshDigit)=x := by
  induction x with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | inl x => exact congrArg (fun t => Sum.inl x :: t) ih
    | inr x => exact congrArg (fun t => Sum.inr x :: t) ih

theorem old_and_fresh_sizes (x : List (Sum ℕ ℕ)) :
    (x.filterMap asFreshDigit).length=x.length-(x.filterMap asOldDigit).length := by
  induction x with
  | nil => simp
  | cons a xs ih =>
    have hOld : (xs.filterMap asOldDigit).length≤xs.length := List.length_filterMap_le asOldDigit xs
    cases a <;> simp only [List.filterMap_cons,asOldDigit,asFreshDigit,List.length_cons,ih] <;> omega

/-- If old positions and the two packed label rails agree, the physical
label stream agrees. With equal pivot selectors this then determines the
entire actual linked word via `NonincidentDecodes.unique`. -/
theorem packed_label_rails_injective {a b : List (Sum ℕ ℕ)}
    (hm : a.map isOldDigit=b.map isOldDigit)
    (ho : a.filterMap asOldDigit=b.filterMap asOldDigit)
    (hf : a.filterMap asFreshDigit=b.filterMap asFreshDigit) : a=b := by
  rw [←expand_old_fresh_labels_roundtrip a,hm,ho,hf,expand_old_fresh_labels_roundtrip]

end JSP960.TrueFourCycle

module

public import CriticalQueryReferenceMarkedStencilProduct
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable Poissonization
noncomputable section
variable {A J : Type*} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]

omit [Fintype A] [Fintype J] in
def referenceMarkOutcome (bin : A→J) (w : Option A→Bool) : Option (Option J) := by
  classical
  exact if w none then
    if h : ∃ a,exactBoolMask ({none,some a} : Finset (Option A)) w then some (some (bin (Classical.choose h)))
    else some none
  else none

omit [Fintype A] [Fintype J] [DecidableEq J] in
theorem reference_unique_single_mark (w : Option A→Bool) (a b : A)
    (ha : exactBoolMask ({none,some a} : Finset (Option A)) w)
    (hb : exactBoolMask ({none,some b} : Finset (Option A)) w) : a=b := by
  have H := (hb (some a)).mp ((ha (some a)).mpr (by simp))
  simpa using H

omit [Fintype J] [DecidableEq J] in
theorem referenceMarkOutcome_tag (bin : A→J) (w : Option A→Bool) (j : J) :
    referenceMarkOutcome bin w=some (some j) ↔
      ∃ a,bin a=j ∧ exactBoolMask ({none,some a} : Finset (Option A)) w := by
  classical
  unfold referenceMarkOutcome
  by_cases hpar : w none=true
  · rw [ite_eq_left hpar]
    split
    · rename_i h
      constructor
      · intro hEq
        exact ⟨Classical.choose h,Option.some.inj (Option.some.inj hEq),Classical.choose_spec h⟩
      · rintro ⟨a,ha,hm⟩
        have hEq := reference_unique_single_mark w _ _ (Classical.choose_spec h) hm
        rw [hEq,ha]
    · rename_i h
      constructor
      · intro hEq; cases hEq
      · rintro ⟨a,_,hExact⟩
        exact (h ⟨a,hExact⟩).elim
  · rw [ite_eq_right hpar]
    constructor
    · intro hEq; cases hEq
    · rintro ⟨a,_,hExact⟩
      exact (hpar ((hExact none).mpr (by simp))).elim

omit [Fintype J] [DecidableEq J] in
theorem referenceMarkOutcome_none (bin : A→J) (w : Option A→Bool) :
    referenceMarkOutcome bin w=none ↔ w none≠true := by
  classical
  unfold referenceMarkOutcome
  by_cases hpar : w none=true
  · rw [ite_eq_left hpar]
    split <;> simp [hpar]
  · simp [hpar]

omit [Fintype J] in
theorem referenceMarked_tag_rate (bin : A→J) (j : J) (q : ℝ) (hp : 0≤q) (hq : q≤1) :
    let p := bitField (E:=Option A) q hp hq
    eventProb p (fun w => referenceMarkOutcome bin w=some (some j)) =
     (((univ : Finset A).filter (fun a => bin a=j)).card:ℝ)*q^2*(1-q)^(Fintype.card A-1) := by
  classical
  dsimp only
  let p := bitField (E:=Option A) q hp hq
  let T := (univ : Finset A).filter (fun a => bin a=j)
  let E (a : A) (w : Option A→Bool) : Prop := exactBoolMask ({none,some a} : Finset (Option A)) w
  have hSum : eventProb p (fun w => referenceMarkOutcome bin w=some (some j))=
      ∑ a∈T,eventProb p (E a) := by
    unfold eventProb
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    by_cases hw : referenceMarkOutcome bin w=some (some j)
    · obtain ⟨a,ha,hm⟩ := (referenceMarkOutcome_tag bin w j).mp hw
      have haT : a∈T := mem_filter.mpr ⟨mem_univ _,ha⟩
      rw [ite_eq_left hw,Finset.sum_eq_single a]
      · simp [E,hm]
      · intro b hb hba
        have hnot : ¬E b w := fun h => hba (reference_unique_single_mark w b a h hm)
        rw [ite_eq_right hnot]
      · exact fun h => (h haT).elim
    · rw [ite_eq_right hw]
      apply (sum_eq_zero fun a ha => ?_).symm
      have hnot : ¬E a w := fun h => hw ((referenceMarkOutcome_tag bin w j).mpr
        ⟨a,(mem_filter.mp ha).2,h⟩)
      rw [ite_eq_right hnot]
  rw [hSum]
  simp_rw [E,p,reference_mark_exactly_one]
  rw [sum_const,nsmul_eq_mul]
  ring

omit [Fintype J] [DecidableEq J] in
theorem referenceMarked_no_birth_rate (bin : A→J) (q : ℝ) (hp : 0≤q) (hq : q≤1) :
    eventProb (bitField (E:=Option A) q hp hq) (fun w => referenceMarkOutcome bin w=none)=1-q := by
  classical
  let p := bitField (E:=Option A) q hp hq
  have hE : (fun w : Option A→Bool => referenceMarkOutcome bin w=none) =
      (fun w => ¬ allPresent ({none} : Finset (Option A)) w) := by
    funext w
    apply propext
    rw [referenceMarkOutcome_none]
    simp [allPresent]
  rw [hE]
  have H := eventProb_split p (fun _ => True) (allPresent ({none}:Finset (Option A)))
  have h₁ : (fun w : Option A→Bool => True ∧ allPresent ({none} : Finset (Option A)) w)=
      allPresent {none} := funext fun _ => true_and _
  have h₂ : (fun w : Option A→Bool => True ∧ ¬ allPresent ({none} : Finset (Option A)) w)=
      (fun w => ¬ allPresent {none} w) := funext fun _ => true_and _
  rw [h₁,h₂,eventProb_true,eventProb_all_present,card_singleton,pow_one] at H
  linarith

theorem referenceMarkOutcome_event_mass (bin : A→J) (q : ℝ) (hp : 0≤q) (hq : q≤1)
    (z : Option (Option J)) :
    (mapLaw (bitField (E:=Option A) q hp hq) (referenceMarkOutcome bin)).mass z =
      eventProb (bitField (E:=Option A) q hp hq) (fun w => referenceMarkOutcome bin w=z) := by
  classical
  unfold eventProb
  change (∑ w, if referenceMarkOutcome bin w=z then _ else _) = _
  exact sum_congr rfl (fun w _ => by by_cases hw : referenceMarkOutcome bin w=z <;> simp [hw])

def referenceBirthColorRates (bin : A→J) (q : ℝ) (hp : 0≤q) (hq : q≤1) (j : Option J) : ℝ :=
  (mapLaw (bitField (E:=Option A) q hp hq) (referenceMarkOutcome bin)).mass (some j)

theorem referenceBirthColorRates_sum (bin : A→J) (q : ℝ) (hp : 0≤q) (hq : q≤1) :
    (∑ j,referenceBirthColorRates bin q hp hq j)=q := by
  have H := (mapLaw (bitField (E:=Option A) q hp hq) (referenceMarkOutcome bin)).total
  rw [Fintype.sum_option,referenceMarkOutcome_event_mass _ _ _ _ none,referenceMarked_no_birth_rate] at H
  unfold referenceBirthColorRates
  linarith

theorem referenceBirthColorRates_nonneg (bin : A→J) (q : ℝ) (hp : 0≤q) (hq : q≤1) :
    ∀ j,0≤referenceBirthColorRates bin q hp hq j :=
  fun j => (mapLaw (bitField (E:=Option A) q hp hq) (referenceMarkOutcome bin)).nonneg (some j)

theorem reference_categorical_site_from_graph_atoms (bin : A→J) (q : ℝ) (hp : 0≤q) (hq : q≤1) :
    let a := referenceBirthColorRates bin q hp hq
    mapLaw (bitField (E:=Option A) q hp hq) (referenceMarkOutcome bin) =
      referenceCategorical a (referenceBirthColorRates_nonneg bin q hp hq)
        ((referenceBirthColorRates_sum bin q hp hq).trans_le hq) := by
  dsimp only
  apply eqLaw_of_mass
  funext z
  cases z with
  | none =>
    change _=1-∑ j,referenceBirthColorRates bin q hp hq j
    rw [referenceBirthColorRates_sum,referenceMarkOutcome_event_mass,referenceMarked_no_birth_rate]
  | some j => rfl

end
end JSP960.CriticalQuery.Reference

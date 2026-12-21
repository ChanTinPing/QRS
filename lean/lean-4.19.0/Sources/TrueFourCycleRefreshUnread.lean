module

public import TrueFourCycleStoppedConflict
public import BookJointSurvivalContinuous
@[expose] public section

/-! One may refresh the genuinely unread tape after an adaptive stop.
The transcript is fixed exactly, and the joint two-copy iid law is
preserved by an involution. This does not make a read clock fresh,
nor condition on a chosen future route. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookJointSurvival.FirstRead
open MeasureTheory Set
noncomputable section

variable {O A : Type*} [DecidableEq O]

def swapUnreadCoordinates (read : Finset O) : Equiv.Perm (O × Bool) where
  toFun i := if i.1 ∈ read then i else (i.1,!i.2)
  invFun i := if i.1 ∈ read then i else (i.1,!i.2)
  left_inv := by
    rintro ⟨o,b⟩
    by_cases h : o ∈ read <;> simp [h]
  right_inv := by
    rintro ⟨o,b⟩
    by_cases h : o ∈ read <;> simp [h]

def readsAt (P : Program O ℝ A) (x : O × Bool → ℝ) : Finset O :=
  ((P.run (fun o => x (o,false))).1).toFinset

def refreshUnread (P : Program O ℝ A) (pins : Finset O) (x : O × Bool → ℝ) : O × Bool → ℝ :=
  x ∘ swapUnreadCoordinates (pins ∪ readsAt P x)

theorem refresh_keeps_transcript (P : Program O ℝ A) (pins : Finset O) (x : O × Bool → ℝ) :
    P.run (fun o => refreshUnread P pins x (o,false)) = P.run (fun o => x (o,false)) := by
  apply run_congr_on_reads
  intro o ho
  have hm : o ∈ pins ∪ readsAt P x := Finset.mem_union_right _ (List.mem_toFinset.mpr ho)
  simp [refreshUnread,swapUnreadCoordinates,Finset.mem_union.mp hm]

theorem refresh_unread_left_exact (P : Program O ℝ A) (pins : Finset O) (x : O × Bool → ℝ) (o : O) :
    refreshUnread P pins x (o,false) = if o ∈ pins ∪ readsAt P x then x (o,false) else x (o,true) := by
  by_cases h : o ∈ pins ∪ readsAt P x
  · simp [refreshUnread,swapUnreadCoordinates,h,Finset.mem_union.mp h]
  · have hN : ¬(o ∈ pins ∨ o ∈ readsAt P x) := fun ho => h (Finset.mem_union.mpr ho)
    simp [refreshUnread,swapUnreadCoordinates,h,hN]

theorem refresh_involutive (P : Program O ℝ A) (pins : Finset O) : Function.Involutive (refreshUnread P pins) := by
  intro x
  have hRead : readsAt P (refreshUnread P pins x) = readsAt P x := by
    unfold readsAt
    rw [refresh_keeps_transcript P pins]
  funext i
  change (x ∘ swapUnreadCoordinates (pins ∪ readsAt P x)) (swapUnreadCoordinates (pins ∪ readsAt P (refreshUnread P pins x)) i) = x i
  rw [hRead]
  exact congrArg x ((swapUnreadCoordinates (pins ∪ readsAt P x)).left_inv i)

def refreshUnreadEquiv (P : Program O ℝ A) (pins : Finset O) : (O × Bool → ℝ) ≃ (O × Bool → ℝ) :=
  (refresh_involutive P pins).toPerm (refreshUnread P pins)

theorem refresh_keeps_fixed_pins (P : Program O ℝ A) (pins : Finset O) (x : O × Bool → ℝ)
    (p : O × Bool) (hp : p.1 ∈ pins) : refreshUnread P pins x p = x p := by
  have hh : p.1 ∈ pins ∪ readsAt P x := Finset.mem_union_left _ hp
  simp [refreshUnread,swapUnreadCoordinates,Finset.mem_union.mp hh]

variable [Fintype O]

theorem refresh_measurable (P : Program O ℝ A) (pins : Finset O)
    (hRead : MeasurableFibers (readsAt P)) : Measurable (refreshUnread P pins) := by
  intro S hS
  have hEq : refreshUnread P pins ⁻¹' S = ⋃ r : Finset O, {x | readsAt P x = r} ∩
      (fun x : O × Bool → ℝ => x ∘ swapUnreadCoordinates (pins ∪ r)) ⁻¹' S := by
    ext x
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq]
    refine ⟨fun h => ⟨readsAt P x,rfl,h⟩,?_⟩
    rintro ⟨r,hr,h⟩
    simpa only [refreshUnread,hr] using h
  rw [hEq]
  exact MeasurableSet.iUnion (fun r => (hRead r).inter
    (hS.preimage (measurable_pi_lambda _ (fun i => measurable_pi_apply _))))

theorem stopped_unread_refresh_preserves_iid (P : Program O ℝ A) (pins : Finset O)
    (hRead : MeasurableFibers (readsAt P))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (refreshUnread P pins)
      (PriorityClockLaw.clockMeasure μ) (PriorityClockLaw.clockMeasure μ) :=
  coordinate_equiv_preserves μ (refreshUnreadEquiv P pins) (refresh_measurable P pins hRead)
    (fun x => ⟨swapUnreadCoordinates (pins ∪ readsAt P x),rfl⟩)

end
end JSP960.TrueFourCycle

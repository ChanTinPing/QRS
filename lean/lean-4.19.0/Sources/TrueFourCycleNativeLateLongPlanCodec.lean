module

public import TrueFourCycleNativeLateLongNamedBudget
@[expose] public section

/-! Explicit fixed-length address for the adaptive named plan.
After coding the already-tested rows and both fresh directions,
decoding is exact on the same physical ordinals. -/
namespace JSP960.TrueFourCycle
noncomputable section

def longPlanOldPhase {L : ℕ} (X : LongConeNamedPlan L) (i : Fin L) : Option (Fin 6) :=
  match X i with
  | .inr (.inl k) => some k
  | _ => none

def longPlanFreshChoice {L : ℕ} (X : LongConeNamedPlan L) (i : Fin L) :
    Option (Bool × Bool × Bool × Bool) :=
  match X i with
  | .inr (.inr q) => some q
  | _ => none

def longPlanOldSet {L : ℕ} (X : LongConeNamedPlan L) : Finset (Fin L) :=
  Finset.univ.filter (fun i=>(longPlanOldPhase X i).isSome)

def longPlanFreshSet {L : ℕ} (X : LongConeNamedPlan L) : Finset (Fin L) :=
  Finset.univ.filter (fun i=>(longPlanFreshChoice X i).isSome)

def encodeLongNamedPlan {L : ℕ}
    (old fresh : Finset (Fin L)) (phase : old→Fin 6) (choice : fresh→Bool × Bool × Bool × Bool) :
    LongConeNamedPlan L :=
  fun i=>if ho : i∈old then .inr (.inl (phase ⟨i,ho⟩))
    else if hn : i∈fresh then .inr (.inr (choice ⟨i,hn⟩)) else .inl ()

theorem long_plan_decodes_old_and_fresh_without_extra_permutation {L : ℕ}
    (old fresh : Finset (Fin L)) (hDis : Disjoint old fresh)
    (phase : old→Fin 6) (choice : fresh→Bool × Bool × Bool × Bool) :
    let X := encodeLongNamedPlan old fresh phase choice
    longPlanOldSet X=old ∧ longPlanFreshSet X=fresh ∧
      (∀ i : old,longPlanOldPhase X i.val=some (phase i)) ∧
      (∀ i : fresh,longPlanFreshChoice X i.val=some (choice i)) := by
  intro X
  have hD (i : fresh) : i.val∉old :=
    fun h=>Finset.disjoint_left.mp hDis h i.property
  have hOld (i : old) : longPlanOldPhase X i.val=some (phase i) := by
    simp [X,longPlanOldPhase,encodeLongNamedPlan,i.property]
  have hFresh (i : fresh) : longPlanFreshChoice X i.val=some (choice i) := by
    simp [X,longPlanFreshChoice,encodeLongNamedPlan,hD i,i.property]
  refine ⟨?_,?_,hOld,hFresh⟩
  · ext i
    change i∈Finset.univ.filter (fun i=>(longPlanOldPhase X i).isSome) ↔ i∈old
    by_cases ho : i∈old <;> by_cases hf : i∈fresh <;>
      simp [X,longPlanOldPhase,encodeLongNamedPlan,ho,hf]
  · ext i
    change i∈Finset.univ.filter (fun i=>(longPlanFreshChoice X i).isSome) ↔ i∈fresh
    by_cases ho : i∈old
    · have hf : i∉fresh := Finset.disjoint_left.mp hDis ho
      simp [X,longPlanFreshChoice,encodeLongNamedPlan,ho,hf]
    · by_cases hf : i∈fresh <;> simp [X,longPlanFreshChoice,encodeLongNamedPlan,ho,hf]

end
end JSP960.TrueFourCycle


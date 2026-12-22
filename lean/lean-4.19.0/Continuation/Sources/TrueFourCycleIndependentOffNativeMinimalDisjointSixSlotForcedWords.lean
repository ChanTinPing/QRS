module

public import TrueFourCycleIndependentOffNativeMinimalDisjointTwoChordRead
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

abbrev OffNativeSixSwitchDescription (k a b : ℕ) :=
  (Fin k→Bool) × Bool × (Fin 6→Fin (k+a+b+1))

/-- Preserve arbitrary trunk directions, the additional right-input
bit and six named exceptions. The dummy slot u represents no
exception; start and switch slots may be repeated in the code. -/
def offNativeSixSwitchPlan (k a b : ℕ) (D : OffNativeSixSwitchDescription k a b) :
    DegreeGateForkPlanCode k a b :=
  (fun j => if h:j.val<k then D.1 ⟨j.val,h⟩
            else decide (¬∃ i : Fin 6,(D.2.2 i).val=j.val), D.2.1)

def offNativeMinimalSixSlotPlans (k a b : ℕ) : Finset (DegreeGateForkPlanCode k a b) :=
  univ.image (offNativeSixSwitchPlan k a b)

theorem off_native_minimal_six_slot_plans_card (k a b : ℕ) :
    (offNativeMinimalSixSlotPlans k a b).card≤2^(k+1)*(k+a+b+1)^6 := by
  unfold offNativeMinimalSixSlotPlans
  refine Finset.card_image_le.trans ?_
  simp [pow_succ,Nat.mul_assoc]

theorem off_native_minimal_six_slot_plan_of_switches (k a b : ℕ)
    (P : DegreeGateForkPlanCode k a b) (exception : Fin 6→Fin (k+a+b+1))
    (h : ∀ j : Fin (k+a+b), k≤j.val → (P.1 j=false ↔ ∃ i : Fin 6,(exception i).val=j.val)) :
    P∈offNativeMinimalSixSlotPlans k a b := by
  let D : OffNativeSixSwitchDescription k a b :=
    (fun j=>P.1 ⟨j.val,by omega⟩,P.2,exception)
  refine mem_image.mpr ⟨D,mem_univ _,?_⟩
  apply Prod.ext
  · funext j
    unfold offNativeSixSwitchPlan
    dsimp only
    by_cases hj : j.val<k
    · simp [hj,D]
    · rw [dite_eq_right hj]
      cases hP : P.1 j
      · have hEx := (h j (by omega)).mp hP
        simp [D,hEx]
      · have hEx : ¬∃ i : Fin 6,(exception i).val=j.val := by
          intro ht
          have hf := (h j (by omega)).mpr ht
          simp [hP] at hf
        simp [D,hEx]
  · rfl

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

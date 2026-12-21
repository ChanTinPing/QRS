module

public import TrueFourCycleIndependentOffNativeMinimalDisjointSixSlotSwitchReadback
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

/-- The kept local intervals cover all except two entrances and two
slots per possible anchor-changing birth. Use a dummy switch outside
the word for a branch with fewer switches. -/
theorem off_native_minimal_plan_from_two_birth_switches
    (k a b s₁ s₂ : ℕ) (P : DegreeGateForkPlanCode k a b)
    (hLock : ∀ j : Fin (k+a+b),k≤j.val →
      j.val≠k → j.val≠k+a → j.val≠s₁ → j.val≠s₁+1 →
      j.val≠s₂ → j.val≠s₂+1 → P.1 j=true) :
    P∈offNativeMinimalSixSlotPlans k a b := by
  let E : Fin 6→ℕ := ![k,k+a,s₁,s₁+1,s₂,s₂+1]
  apply off_native_minimal_six_slot_plan_from_six_slots k a b P E
  intro j hTail hF
  by_cases h0 : j.val=k
  · exact ⟨0,h0.symm⟩
  by_cases h1 : j.val=k+a
  · exact ⟨1,h1.symm⟩
  by_cases h2 : j.val=s₁
  · exact ⟨2,h2.symm⟩
  by_cases h3 : j.val=s₁+1
  · exact ⟨3,h3.symm⟩
  by_cases h4 : j.val=s₂
  · exact ⟨4,h4.symm⟩
  by_cases h5 : j.val=s₂+1
  · exact ⟨5,h5.symm⟩
  have hT := hLock j hTail h0 h1 h2 h3 h4 h5
  rw [hT] at hF
  cases hF

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import TrueFourCycleIndependentOffNativeMinimalDisjointSixSlotForcedWords
public import TrueFourCycleIndependentOffNativeMinimalDisjointAtlasCut
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

/-- The start of a retained interval need not actually have a false
direction bit. Erase such dummy exceptions after reading the literal
code; this gives exact membership in the finite plan roster. -/
theorem off_native_minimal_six_slot_plan_from_six_slots (k a b : ℕ)
    (P : DegreeGateForkPlanCode k a b) (candidates : Fin 6→ℕ)
    (hCover : ∀ j : Fin (k+a+b),k≤j.val → P.1 j=false →
      ∃ i : Fin 6,candidates i=j.val) :
    P∈offNativeMinimalSixSlotPlans k a b := by
  classical
  let u := k+a+b
  let E (i : Fin 6) : Fin (k+a+b+1) :=
    if hi : candidates i<u then
      if P.1 ⟨candidates i,hi⟩=false then ⟨candidates i,by omega⟩ else ⟨u,by omega⟩
    else ⟨u,by omega⟩
  apply off_native_minimal_six_slot_plan_of_switches _ _ _ P E
  intro j hk
  constructor
  · intro h
    obtain ⟨i,hi⟩ := hCover j hk h
    refine ⟨i,?_⟩
    have hlt : candidates i<u := hi.symm ▸ j.isLt
    have hb : P.1 ⟨candidates i,hlt⟩=false := by
      have he : (⟨candidates i,hlt⟩ : Fin u)=j := Fin.ext hi
      exact he.symm ▸ h
    simp only [E,dite_eq_left hlt,ite_eq_left hb]
    exact hi
  · rintro ⟨i,hi⟩
    have hju : j.val<u := j.isLt
    unfold E at hi
    split at hi
    · rename_i hlt
      split at hi
      · rename_i hb
        exact (show (⟨candidates i,hlt⟩ : Fin u)=j from Fin.ext hi) ▸ hb
      · change u=j.val at hi
        omega
    · change u=j.val at hi
      omega

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

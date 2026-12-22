module

public import TrueFourCycleIndependentOffNativeSharedUnequalForcedArm
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- In the physical fork code only the common trunk, the two
first-arm choices, and the separately recorded right entrance can
remain free. Keep the unused bits canonical (true), so no excess
factor appears even with an empty arm. -/
def offNativeSharedUnequalForcedPlans (k a b : ℕ) : Finset (DegreeGateForkPlanCode k a b) :=
  univ.filter (fun D=>∀ j : Fin (k+a+b), k≤j.val → j.val≠k → j.val≠k+a → D.1 j=true)

theorem off_native_shared_unequal_forced_plans_card (k a b : ℕ) :
    (offNativeSharedUnequalForcedPlans k a b).card≤2^(k+3) := by
  let U := offNativeSharedUnequalForcedPlans k a b
  let inspect (D : DegreeGateForkPlanCode k a b) (j : ℕ) : Bool :=
    if h : j<k+a+b then D.1 ⟨j,h⟩ else true
  let E (D : U) : (Fin k→Bool)×Bool×Bool×Bool :=
    (fun i=>inspect D.val i.val,inspect D.val k,inspect D.val (k+a),D.val.2)
  have hE : Function.Injective E := by
    intro d e h
    have hk := congrArg Prod.fst h
    have hl := congrArg (fun z : (Fin k→Bool)×Bool×Bool×Bool=>z.2.1) h
    have hr := congrArg (fun z : (Fin k→Bool)×Bool×Bool×Bool=>z.2.2.1) h
    have hb := congrArg (fun z : (Fin k→Bool)×Bool×Bool×Bool=>z.2.2.2) h
    apply Subtype.ext
    refine Prod.ext ?_ hb
    funext j
    by_cases h₀ : j.val<k
    · have hx := congrFun hk ⟨j.val,h₀⟩
      simpa [E,inspect,j.isLt] using hx
    · by_cases h₁ : j.val=k
      · change inspect d.val k = inspect e.val k at hl
        have hj := (congrArg (inspect d.val) h₁).trans (hl.trans (congrArg (inspect e.val) h₁).symm)
        simpa only [inspect,dite_eq_left j.isLt] using hj
      · by_cases h₂ : j.val=k+a
        · change inspect d.val (k+a) = inspect e.val (k+a) at hr
          have hj := (congrArg (inspect d.val) h₂).trans (hr.trans (congrArg (inspect e.val) h₂).symm)
          simpa only [inspect,dite_eq_left j.isLt] using hj
        · have hd := (Finset.mem_filter.mp d.property).2 j (by omega) h₁ h₂
          have he := (Finset.mem_filter.mp e.property).2 j (by omega) h₁ h₂
          exact hd.trans he.symm
  have hCard := Fintype.card_le_of_injective E hE
  simpa [U,Fintype.card_coe,pow_add,Nat.mul_assoc] using hCard

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy

module

public import TrueFourCycleEffectiveSignedPrefixSpokeIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set intervalIntegral
open scoped Interval
noncomputable section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem effective_dyson_local_field_congr
    (right : Bool) (F G f g : ℝ→A) (a b : ℝ) (hab : a≤b)
    (hFG : EqOn F G (Icc a b)) (hfg : EqOn f g (Icc a b)) (k : ℕ) :
    orderedLinkDyson right a F f k b=orderedLinkDyson right a G g k b := by
  induction k generalizing b with
  | zero => exact hfg ⟨hab,le_rfl⟩
  | succ k ih =>
    unfold orderedLinkDyson orderedLinkVolterra
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab] at hx
    have h := ih x hx.1
      (fun y hy=>hFG (show y∈Icc a b from ⟨hy.1,hy.2.trans hx.2⟩))
      (fun y hy=>hfg (show y∈Icc a b from ⟨hy.1,hy.2.trans hx.2⟩))
    dsimp only
    rw [h,hFG hx]

theorem effective_evolution_local_field_congr [CompleteSpace A]
    (right : Bool) (F G : ℝ→A) (a b : ℝ) (hab : a≤b)
    (hFG : EqOn F G (Icc a b)) :
    effectiveOrderedEvolution right a F b=effectiveOrderedEvolution right a G b := by
  unfold effectiveOrderedEvolution
  exact tsum_congr fun k=>effective_dyson_local_field_congr right F G _ _ a b hab hFG
    (fun _ _=>rfl) k

#print axioms effective_evolution_local_field_congr
end
end JSP960.TrueFourCycle


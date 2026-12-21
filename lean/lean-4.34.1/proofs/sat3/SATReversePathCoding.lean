module

public import SATReverseRouteExchangeCore
@[expose] public section

/-! A prescribed route address is worth at most one path in expectation.
Pointwise injection only needs to hold within the single realised word;
no assumptions on independence or conditional degrees are used. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory ProbabilityTheory Finset
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

variable {J : Type} [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]
variable {A : Type}

structure ExitCode (J A : Type) where
  atTurn : ∀ {a b : J},WordTurn J a b→A
  unique : ∀ {a : J} (side : Bool) (q : MarkedAt a),
    Function.Injective (fun j : OtherOccurrence q.val=>atTurn (actualTurnAtPort side q j))

namespace ExitCode
variable (E : ExitCode J A)

def path {a b : J} : WordPath J a b→List A
  | .nil _ => []
  | .cons u r => E.atTurn u :: path r

variable [DecidableEq A]

theorem route_le (W : ActualWordSides J) (r : List Bool) (a : J)
    (v : List A) (y : ℝ≥0∞) :
    actualRouteRead W r a (fun _ p=>if E.path p=v then y else 0) ≤ y := by
  induction r generalizing a v with
  | nil =>
    rw [actualRouteRead]
    split
    · exact le_rfl
    · exact bot_le
  | cons s r ih =>
    let _ : IsFiniteMeasure (wordSocketLaw (W.law s)) := (W.same s).symm ▸ W.finitePorts
    let _ : IsProbabilityMeasure (markContinuation (W.law s) a) := markContinuation_probability (W.law s) a
    rw [actualRouteRead]
    refine le_trans (b:=∫⁻ _q,y ∂markContinuation (W.law s) a) (lintegral_mono ?_) (by simp)
    intro q
    dsimp only [sendFromWord]
    split
    · rename_i h
      cases v with
      | nil =>
        simp only [path,List.cons_ne_nil,ite_false,actualRouteRead_sum,mul_zero,tsum_zero]
        exact bot_le
      | cons x v =>
        by_cases hx : ∃ j : OtherOccurrence q,E.atTurn (actualTurnAtPort s (⟨q,h⟩ : MarkedAt a) j)=x
        · obtain ⟨j,hj⟩ := hx
          rw [tsum_eq_single j]
          · simp only [path,List.cons.injEq,hj,true_and]
            exact ih _ _
          · intro i hij
            have hn : E.atTurn (actualTurnAtPort s (⟨q,h⟩ : MarkedAt a) i)≠x := by
              intro e
              exact hij (E.unique s ⟨q,h⟩ (e.trans hj.symm))
            simp only [path,List.cons.injEq,hn,false_and,ite_false,actualRouteRead_sum,mul_zero,tsum_zero]
        · have hn := not_exists.mp hx
          simp only [path,List.cons.injEq,hn,false_and,ite_false,actualRouteRead_sum,mul_zero,tsum_zero]
          exact bot_le
    · exact bot_le

theorem address_charge_le {I : Type} (W : ActualWordSides J) (r : List Bool) (a : J)
    (F : ∀ b,WordPath J a b→ℝ≥0∞) (v : I→List A) (y : I→ℝ≥0∞)
    (h : ∀ b (p : WordPath J a b),p.sideRoute=r →
      F b p ≤ ∑' i,if E.path p=v i then y i else 0) :
    actualRouteRead W r a F ≤ ∑' i,y i := by
  rw [actualRouteRead_sum]
  refine le_trans ((_root_.tsum_le_tsum (α := ENNReal)) fun p : RoutedFrom a r=>
    mul_le_mul_right (h _ _ p.property) (p.val.2.mass W)) ?_
  simp_rw [← ENNReal.tsum_mul_left]
  rw [(_root_.tsum_comm (α := ENNReal))]
  apply (_root_.tsum_le_tsum (α := ENNReal))
  intro i
  simpa only [actualRouteRead_sum] using E.route_le W r a (v i) (y i)

#print axioms address_charge_le
end ExitCode
end Response.SATModel.ReverseReport

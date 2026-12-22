module

public import PriorityClockLaw
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory
open scoped ENNReal
noncomputable section

/-- Extend an ordering only by appending the distinguished off-pivot clock. -/
def appendOffPivotLast {J : Type*} (m : ℕ) :
    (Fin m ≃ J) ↪ (Fin (m+1) ≃ (J⊕Unit)) where
  toFun e := finSumFinEquiv.symm.trans (Equiv.sumCongr e finOneEquiv)
  inj' := by
    intro e f h
    ext i
    have H := congrArg (fun z : Fin (m+1) ≃ (J⊕Unit) => z (Fin.castAdd 1 i)) h
    simpa [Equiv.trans_apply] using H

@[simp] theorem appendOffPivotLast_apply_cast {J : Type*} {m : ℕ}
    (e : Fin m ≃ J) (i : Fin m) :
    appendOffPivotLast m e (Fin.castSucc i)=Sum.inl (e i) := by
  change (Equiv.sumCongr e finOneEquiv)
    (finSumFinEquiv.symm (Fin.castAdd 1 i))=_
  simp

@[simp] theorem appendOffPivotLast_apply_last {J : Type*} {m : ℕ} (e : Fin m ≃ J) :
    appendOffPivotLast m e (Fin.last m)=Sum.inr () := by
  change (Equiv.sumCongr e finOneEquiv)
    (finSumFinEquiv.symm (Fin.last m))=_
  simp

/-- With the extra clock last, every retained order has probability
1/(m+1) times the probability without that extra coordinate. -/
theorem append_off_pivot_last_ranking_mass {J : Type*} [Fintype J] {m : ℕ}
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (S : Finset (Fin m ≃ J)) :
    PriorityClockLaw.clockMeasure μ (PriorityClockLaw.rankingEvent (S.map (appendOffPivotLast m))) =
      PriorityClockLaw.clockMeasure μ (PriorityClockLaw.rankingEvent S) *
        (((m+1:ℕ):ℝ≥0∞)⁻¹) := by
  rw [PriorityClockLaw.measure_rankingEvent,PriorityClockLaw.measure_rankingEvent,
    Finset.card_map,Nat.factorial_succ,Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top m.factorial))
      (Or.inl (ENNReal.natCast_ne_top (m+1)))]
  ac_rfl

end
end JSP960.TrueFourCycle

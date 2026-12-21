module

public import SATEnergyFixedWindowGrow
public import SATEnergyFixedWindowVBlock
@[expose] public section

/-! At a legal input the two arms cannot both contain a warning.
Hence erasing one slot on the recipient arm has no effect on whether
it sends an outgoing warning. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

open ReverseReport
variable {w : LiteralEdgeWorld}

theorem no_conflict (hw : sceneMatches w) :
    ¬(hit (pulses w.1.1 w.2.1) true ∧
       ((R w.2).2=true ∨ hit (pulses w.1.1 w.2.1) false)) := by
  have hr : matchedHalfCondition (w.1.1,w.2.1) := hw.2 0
  rintro ⟨h,h'|h'⟩
  · exact hw.1 ⟨(pulse_root hr).mpr h, Bool.and_eq_true _ _ |>.mp h'⟩
  · have hl := (hr.2 [] (nil_mem_boundedAddresses _ _)).2
    have ht := (hit_iff (p:=w.1.1) (r:=w.2.1) hr.1 true).mpr h
    have hf := (hit_iff (p:=w.1.1) (r:=w.2.1) hr.1 false).mpr h'
    exact hl.elim ht hf

theorem grow_false (w : LiteralEdgeWorld) (i : Slot w.1.1) :
    ¬ previousArmSafe false none (grow w i) ↔ hit (pulses w.1.1 w.2.1) true := by
  constructor
  · intro h
    by_contra hn
    apply h
    intro j hj _
    have e := grow_hit_other w i ⟨j,hj⟩
    exact Bool.eq_false_iff.mpr (fun p => hn ⟨⟨j,hj⟩,e.symm.trans p⟩)
  · rintro ⟨j,hj⟩ h
    have h0 := h j.val j.isLt (by simp)
    rw [grow_hit_other,hj] at h0
    contradiction

theorem grow_true (w : LiteralEdgeWorld) (i : Slot w.1.1) :
    ¬ previousArmSafe true none (grow w i) ↔
      ((R w.2).2=true ∨ hit (pulses w.1.1 w.2.1) false) := by
  constructor
  · intro h
    by_contra hn
    apply h
    intro j hj _
    have hl (k : Fin (sizes w.1.1 false + 1)) :
        namedRootClauseHit true k.val (grow w i).2 = false := by
      induction k using Fin.succAboveCases i with
      | x => exact Bool.eq_false_iff.mpr (fun p => hn (.inl ((grow_hit w i).symm.trans p)))
      | p j => exact Bool.eq_false_iff.mpr (fun p => hn (.inr ⟨j,(grow_hit_same w i j).symm.trans p⟩))
    exact hl ⟨j,hj⟩
  · rintro (h|⟨j,hj⟩) hs
    · exact Bool.false_ne_true ((hs i.val i.isLt (by simp)).symm.trans ((grow_hit w i).trans h))
    · exact Bool.false_ne_true ((hs (i.succAbove j).val (i.succAbove j).isLt
        (by simp)).symm.trans ((grow_hit_same w i j).trans hj))

theorem grow_out (hw : sceneMatches w) (i : Slot w.1.1) (a : Bool) (j : ℕ) :
    (variablePortBits (!a) j (grow w i)).1 = issue (R w.2).2 w.1.1 w.2.1 a := by
  let u := fun n : ℕ => (w.1.1,(w.2.1 n).2)
  have go (s : Bool) : upwardHitFrom u [] s ↔ hit (pulses w.1.1 w.2.1) s :=
    hit_iff (p:=w.1.1) (r:=u) rfl s
  have h := no_conflict hw
  have red (s : Bool) (hh : ¬ previousArmSafe (!s) none (grow w i)) :
      previousArmSafe s (some j) (grow w i) := by
    have hs : previousArmSafe s none (grow w i) := by
      by_contra hx
      cases s
      · exact h ⟨(grow_false w i).mp hx,(grow_true w i).mp hh⟩
      · exact h ⟨(grow_false w i).mp hh,(grow_true w i).mp hx⟩
    exact fun k hk _ => hs k hk (by simp)
  apply Bool.eq_iff_iff.mpr
  change decide (¬ previousArmSafe (!(!a)) none (grow w i) ∧
    previousArmSafe (!a) (some j) (grow w i)) = true ↔
    (if a then decide ((R w.2).2=true ∨ upwardHitFrom u [] false)
      else decide (upwardHitFrom u [] true)) = true
  rw [decide_eq_true_eq,and_iff_left_of_imp (red (!a)),Bool.not_not]
  cases a
  · simp only [Bool.false_eq_true,↓reduceIte,decide_eq_true_eq,go,grow_false]
  · simp only [↓reduceIte,decide_eq_true_eq,go,grow_true]

#print axioms grow_out
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end

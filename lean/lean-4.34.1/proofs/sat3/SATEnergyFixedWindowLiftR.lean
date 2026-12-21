module

public import SATEnergyFixedWindowObserveR
public import SATEnergyFixedWindowNull
@[expose] public section

/-! A clause estimate tested under the true Palm law remains valid
after selecting any address in a reconstructed variable. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

open ReverseReport ReverseReport.Cavity
variable {k : ℕ}

theorem fan_billed {t : Cyl} {g : UnitProbe} (hg : Measurable g)
    (h : Billed (askC t) g) (s : Bool) :
    ∀ᵐ w ∂rootedClauseWarningLaw, ∀ i : Slot w.1.1, ∀ c : PhysicalClauseIndex w.1.1,
      charge t (shade s c.1) (outFlag s w i c) ≤
        (g (flagView (outFlag s w i c))).val := by
  let P := fun b (x : Cavity.Flag) =>
    charge t b (b,x.2) ≤ (g (flagView (b,x.2))).val
  have hp (b : Bool) : MeasurableSet {x | P b x} := by
    have H : Measurable (fun x : Cavity.Flag => (b,x.2)) :=
      measurable_const.prodMk measurable_snd
    exact measurableSet_le ((charge_m t b).comp H)
      (measurable_subtypeVal.comp (hg.comp (flagView_m.comp H)))
  have hs (b a : Bool) : ∀ᵐ w ∂rootedClauseWarningLaw, P b (flag (w,a)) := charge_billed h b
  filter_upwards [ae_all_iff.mpr (fun b => rein_flags (hp b) (hs b))] with w hw
  intro i c
  have he := hw (shade s c.1) i
  rw [rein_grow w i] at he
  have hj : position i c < (originalSignArm (grow w i).1 (!c.1)).1 := by
    rcases c with ⟨a,j⟩
    cases a
    · exact (i.succAbove j).isLt
    · exact j.isLt
  exact he (!c.1) ⟨position i c,hj⟩

def extendTest (T : Fin k → Cyl) (j : ℕ) : Cyl :=
  if h : j<k then T ⟨j,h⟩ else .any

theorem fan_paid {T : Fin k → Cyl} {G : Fin k → UnitProbe}
    (hG : ∀ j, Measurable (G j)) (h : ∀ j, Billed (askC (T j)) (G j)) (s : Bool) :
    ∀ᵐ w ∂rootedClauseWarningLaw, ∀ i : Slot w.1.1, ∀ c : PhysicalClauseIndex w.1.1,
      (∫ u,valueV T s (R w.2).2 w.1.1 w.2.1 i c u ∂fibreV w.1.1 w.2.1 c) ≤
        (extendProbe G (slotV s w.1.1 i c)
          (streamR s (grow w i) (slotV s w.1.1 i c))).val := by
  have hh (j : ℕ) : Billed (askC (extendTest T j)) (extendProbe G j) := by
    unfold extendTest extendProbe
    split
    · exact h _
    · have e : askC .any = fun _ _ => 1 := by
        funext a w
        simp [askC,testPair,accept]
      rw [e]
      exact one_bill
  filter_upwards [ae_all_iff.mpr (fun j => fan_billed (extendProbe_measurable hG j) (hh j) s),
    actualRootedClause_matches] with w hw hmatch
  intro i c
  rw [observe_child]
  refine le_trans (le_of_eq ?_) (hw (slotV s w.1.1 i c) i c)
  refine charge_in _ _ _ _ w.1.1 w.2.1 c ?_ (grow_out hmatch i c.1 (position i c)) ?_
  · rcases c with ⟨a,j⟩
    cases a
    · exact grow_row_same w i j
    · exact grow_row_other w i j
  · rcases c with ⟨a,j⟩
    cases a
    · exact grow_hit_same w i j
    · exact grow_hit_other w i j

#print axioms fan_paid
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end

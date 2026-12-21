module

public import SATEnergyFixedWindowRank
@[expose] public section

/-! A root warning and every outgoing hit are already determined by the
ordered list of clause conjunctions. The same finite list leaves the
attached history pairs independent between distinct slots. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest


abbrev VBits (p : WholeHalf) := PhysicalClauseIndex p → Bool
def pulses (p : WholeHalf) (r : MarkedPath) : VBits p :=
  groupedWarningBits p (decodeActualClauseReports p r)
theorem pulses_m (p : WholeHalf) : Measurable (pulses p) :=
  (groupedWarningBits_measurable p).comp (decodeActualClauseReports_measurable p)
def hit {p : WholeHalf} (b : VBits p) (s : Bool) :=
  ∃ j : Fin (sizes p s),b ⟨s,j⟩ = true

theorem pulse_label (p : WholeHalf) (r : MarkedPath) (c : PhysicalClauseIndex p) :
    pulses p r c = (warningRead r [(c.1,c.2.val,false)] && warningRead r [(c.1,c.2.val,true)]) := by
  unfold pulses groupedWarningBits decodeActualClauseReports groupPhysicalChild decodeActualChildren
    rootWarning
  rw [shiftedHalf_warning,shiftedHalf_warning]
  rfl

theorem hit_iff {p : WholeHalf} {r : MarkedPath} (h : (r 0).1=p) (s : Bool) :
    upwardHitFrom r [] s ↔ hit (pulses p r) s := by
  unfold upwardHitFrom completeLocalSafe hit
  simp only [walkHalves,h,List.nil_append,pulse_label,Bool.and_eq_true]
  push Not
  exact ⟨fun ⟨i,hi,ht⟩ => ⟨⟨i,hi⟩,ht⟩,fun ⟨i,ht⟩ => ⟨i.val,i.isLt,ht⟩⟩

theorem pulse_root {p : WholeHalf} {r : MarkedPath} (h : matchedHalfCondition (p,r)) :
    rootWarning r=true ↔ hit (pulses p r) true :=
  (upwardWarning_iff r [] (h.2 [] (nil_mem_boundedAddresses _ _))).trans (hit_iff h.1 true)

theorem issue_eq {p : WholeHalf} {r u : MarkedPath}
    (h : pulses p u=pulses p r) (q s : Bool) :
    issue q p u s = issue q p r s := by
  let fix := fun r : MarkedPath => fun n : ℕ => (p,(r n).2)
  have hp (a : Bool) : upwardHitFrom (fix u) [] a ↔ upwardHitFrom (fix r) [] a := by
    rw [hit_iff (p:=p) rfl, hit_iff (p:=p) rfl]
    change hit (pulses p u) a ↔ hit (pulses p r) a
    rw [h]
  change (if s then decide (q=true ∨ upwardHitFrom (fix u) [] false)
    else decide (upwardHitFrom (fix u) [] true)) =
    (if s then decide (q=true ∨ upwardHitFrom (fix r) [] false)
    else decide (upwardHitFrom (fix r) [] true))
  simp only [hp]

theorem wordV_congr {p : WholeHalf} {r u : MarkedPath}
    (h : pulses p u=pulses p r) (h₀ : rootWarning u=rootWarning r)
    (s q : Bool) (j : Slot p) : wordV s q p u j=wordV s q p r j := by
  unfold wordV
  apply congrArg
  funext a
  rcases a with _|c
  · exact congrArg (fun b => (s,(defaultSignedEdge 0).2.1,b,q)) h₀
  · exact congrArg₂ (fun b e => (shade s c.1,(defaultSignedEdge 0).2.1,b,e))
      (issue_eq h q c.1) (congrFun h c)

theorem pulse_product :
    ∀ᵐ p ∂wholeBareLaw, ∀ᵐ r ∂halfFullKernel p,
      Measure.map (decodeActualClauseReports p)
        (ProbabilityTheory.cond (halfFullKernel p) (pulses p ⁻¹' {pulses p r})) =
      Measure.pi (fun c => ProbabilityTheory.cond (rawOneClauseHistory p c)
        (clauseBitEvent (pulses p r c))) := by
  filter_upwards [actualHalf_clause_reports_after_true_bits,halfMatched_ae] with p hp hr
  filter_upwards [hr] with r hh
  have hl := (hh.2 [] (nil_mem_boundedAddresses _ _)).2
  have hn (s) (hs : completeLocalSafe r [] s) :
      ∀ i : Fin (sizes p s),pulses p r ⟨s,i⟩ = false := by
    intro i
    exact Bool.eq_false_iff.mpr fun hb => ((hit_iff hh.1 s).mpr ⟨i,hb⟩) hs
  exact hp (pulses p r) (hl.imp (hn true) (hn false))

#print axioms pulse_product
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end

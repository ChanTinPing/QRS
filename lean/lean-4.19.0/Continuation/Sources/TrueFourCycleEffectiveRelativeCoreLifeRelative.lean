module

public import TrueFourCycleEffectiveRelativeCoreLifeTail
public import TrueFourCycleEffectiveRelativeCorePortTailDivide
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory Filter JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.InvocationProgram
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Replay JSP960.BookSingleSurvival.Catalog
open scoped Classical Topology BigOperators ENNReal
noncomputable section

theorem effective_core_native_port_life_relative {g : Graph} {os : List Offer} {L : ℕ}
    (ban : Finset Offer) (d : ℕ) (e : HostEdge g) {t m ε a : ℝ} (ht : t<2) (hm : 0 < m)
    (ha : a ≤ ε*m)
    (hb : let c := outsideSingleCall (os:=os) ban L e
      |((Measure.pi (fun _ : Address Unit g (trimOffers os ban) L=>clockMeasure))
        {f | ((callScan c (d+1) t).run f).2=true}).toReal-m|≤61480*ε*|m|+a) :
    |offLifetimeTail (nativeEffectivePortLifeLaw (os:=os) (B:=L) ban d e) t/m-1|≤61481*ε := by
  rw [effective_core_native_port_life_tail_exact ban d e ht]
  rw [←div_self hm.ne',←sub_div,abs_div,abs_of_pos hm]
  apply (div_le_iff₀ hm).mpr
  have h := hb.trans (add_le_add_right ha _)
  rw [abs_of_pos hm] at h
  exact h.trans_eq (by ring)

#print axioms effective_core_native_port_life_relative
end
end JSP960.TrueFourCycle

module

public import TrueFourCycleNativeConePortPack
public import TrueFourCycleEffectiveDeadlineRectangle
public import TrueFourCycleEffectiveRelativeCoreOutsideTape
public import BookPrivateCavityStrictTape
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory Filter JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.InvocationProgram
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Replay JSP960.BookSingleSurvival.Catalog
open scoped Classical Topology BigOperators ENNReal
noncomputable section

set_option maxHeartbeats 2200000 in
theorem effective_core_native_port_life_tail_exact {g : Graph} {os : List Offer} {L : ℕ}
    (ban : Finset Offer) (d : ℕ) (e : HostEdge g) {t : ℝ} (ht : t<2) :
    let c := outsideSingleCall (os:=os) ban L e
    offLifetimeTail (nativeEffectivePortLifeLaw (os:=os) (B:=L) ban d e) t =
      ((Measure.pi (fun _ : Address Unit g (trimOffers os ban) L=>clockMeasure))
        {f | ((callScan c (d+1) t).run f).2=true}).toReal := by
  intro c
  let O := Address Unit g (trimOffers os ban) L
  let μ : Measure (O→ℝ) := Measure.pi (fun _ : O=>clockMeasure)
  let die := effectivePortLifeOnBlock (os:=os) (B:=L) ban e d
  have hM : Measurable die := measurable_effective_port_life_on_block ban e d
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  have hne : ∀ᵐ f ∂μ, ∀ a : O,f a≠t := by
    rw [Filter.eventually_all]
    intro a
    rw [ae_iff]
    simp only [not_not]
    change μ (Function.eval a ⁻¹' ({t}:Set ℝ))=0
    exact Measure.pi_eval_preimage_null _ (by simp [clockMeasure])
  unfold offLifetimeTail nativeEffectivePortLifeLaw
  rw [Measure.map_apply hM measurableSet_Ioi]
  congr 1
  apply measure_congr
  filter_upwards [hne] with f hf
  apply propext
  change t<die f ↔ ((callScan c (d+1) t).run f).2=true
  let get : EffectiveScopedBase g os L ban→ℝ := fun
    | .inl _ => 0
    | .inr (_,a) => f a
  have h0 : die f=effectivePortLife ban get e d := rfl
  have hbit : routedOutsideBit ban get (d+1) e t=((callScan c (d+1) t).run f).2 :=
    congrArg Prod.snd (timed_reads f catalog nextCall (d+1) c t)
  have hEq' : t≠die f := by
    intro h
    have hm : t∈insert 2 (effectivePortKillerMarks ban get e d) := by
      rw [h,h0]
      exact Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hm with h2|hm
    · exact ht.ne h2
    · obtain ⟨a,_,ha,_⟩ := (effective_port_killer_membership ban get e d t).mp hm
      exact hf a ha
  rw [←hbit,routed_outside_bit_eq_le_effective_port_life ban get e d t ht.le,←h0]
  exact ⟨le_of_lt,fun h=>lt_of_le_of_ne h hEq'⟩

#print axioms effective_core_native_port_life_tail_exact
end
end JSP960.TrueFourCycle

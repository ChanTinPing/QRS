module

public import TrueFourCycleEffectiveSignedResourceProxyTetraNativeNeutral
public import TrueFourCycleEffectiveRelativeCoreLifeTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.InvocationProgram
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open scoped Classical
noncomputable section

theorem effective_tetra_native_life_on_timezero {g : Graph} {os : List Offer} {B : ℕ}
    (ban : Finset Offer) (e : HostEdge g) (d : ℕ) :
    nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d e (Ioi (0:ℝ))=1 := by
  let O := Address Unit g (trimOffers os ban) B
  let P : Measure (O→ℝ) := Measure.pi (fun _ : O=>clockMeasure)
  unfold nativeEffectivePortLifeLaw
  rw [Measure.map_apply (measurable_effective_port_life_on_block ban e d) measurableSet_Ioi]
  have hE : ∀ᵐ f : O→ℝ ∂P, 0<effectivePortLifeOnBlock (os:=os) (B:=B) ban e d f := by
    filter_upwards [iid_clock_coordinates_unit (I:=O)] with f hf
    unfold effectivePortLifeOnBlock
    let times := ((catalog (outsideSingleCall (os:=os) ban B e)).toFinset.filter
      (fun a=>(timed f catalog nextCall d (nextCall a) (f a)).2=true)).image f
    change 0<(insert 2 times).min' _
    have hm := Finset.min'_mem (insert 2 times) (Finset.insert_nonempty _ _)
    rcases Finset.mem_insert.mp hm with h|h
    · rw [h]
      norm_num
    · obtain ⟨a,_,h⟩ := Finset.mem_image.mp h
      rw [←h]
      exact (hf a).1
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  change P (effectivePortLifeOnBlock (os:=os) (B:=B) ban e d ⁻¹' Ioi 0)=1
  haveI : IsProbabilityMeasure P := by unfold P; infer_instance
  have hM : P (effectivePortLifeOnBlock (os:=os) (B:=B) ban e d ⁻¹' Ioi 0)=P univ :=
    (ae_iff_measure_eq (measurable_effective_port_life_on_block ban e d
      measurableSet_Ioi).nullMeasurableSet).mp hE
  exact hM.trans (measure_univ : P univ=1)

#print axioms effective_tetra_native_life_on_timezero
end
end JSP960.TrueFourCycle


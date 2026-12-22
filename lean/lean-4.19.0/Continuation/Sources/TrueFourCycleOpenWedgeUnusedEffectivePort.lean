module

-- UNVERIFIED source draft; the component providers are from the serial overlay.
public import TrueFourCycleNativeConePortPack
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
@[expose] public section

/-! The virtual closing resource has no physical proposal row.
It contributes exactly the constant lifetime 2, never a calibrated
physical survival factor or an additional path orientation. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {B : ℕ}

theorem unused_native_port_catalog_nil (ban : Finset Offer) (e : HostEdge g)
    (hNever : ∀ U∈os,e.val∉U.edges) :
    catalog (outsideSingleCall (os:=os) ban B e)=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  obtain ⟨f,hf,hIn⟩ := (catalog_mem.mp ha).2.2
  rw [outside_single_focus,Finset.mem_singleton] at hf
  subst f
  have hActual : a.2.val∈os :=
    (mem_trim_iff os ban a.2.val).mp (List.mem_toFinset.mp a.2.property) |>.1
  exact hNever a.2.val hActual hIn

theorem unused_native_port_life_eq_two (ban : Finset Offer) (e : HostEdge g) (d : ℕ)
    (hNever : ∀ U∈os,e.val∉U.edges) :
    effectivePortLifeOnBlock (os:=os) (B:=B) ban e d=fun _=>2 := by
  funext f
  unfold effectivePortLifeOnBlock
  simp [unused_native_port_catalog_nil (B:=B) ban e hNever]

theorem unused_native_port_law_eq_dirac_two (ban : Finset Offer) (e : HostEdge g) (d : ℕ)
    (hNever : ∀ U∈os,e.val∉U.edges) :
    nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d e=Measure.dirac (2:ℝ) := by
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : IsProbabilityMeasure (PriorityClockLaw.clockMeasure
      (I:=Address Unit g (trimOffers os ban) B) clockMeasure) := by
    unfold PriorityClockLaw.clockMeasure
    infer_instance
  rw [nativeEffectivePortLifeLaw,unused_native_port_life_eq_two (B:=B) ban e d hNever,
    Measure.map_const,measure_univ,one_smul]

end
end JSP960.TrueFourCycle

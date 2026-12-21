module

public import TrueFourCycleNativeRetainedIntegral
public import BookPrivateCavityPaidPairWindow
@[expose] public section

/-! A finite named-continuation ban in the first private row costs
only the omitted ordinary competitor probabilities, even for a very
rare paid side envelope. The one raw candidate mark is integrated
independently of its proper descendants at a fixed cutoff. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Eager
open JSP960.BookSingleSurvival.Replay JSP960.BookSingleSurvival.CandidateIntegral
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookPrivateCavity JSP960.BookJointSurvival.FirstRead
open MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {R : Type*} [Fintype R] {g : Graph} {os : List Offer} {B : ℕ}
local instance : DecidableEq (Address R g os B) := Classical.decEq _

theorem candidate_proper_child_section_eq_callMass
    (a : Address R g os B) (fuel : ℕ) (hCap : a.1.history.back.length+fuel≤B) (t : ℝ) :
    (Measure.pi (fun _ : {q : Address R g os B // q≠a}=>clockMeasure))
        {rest | childPass a fuel t rest}=callMass (nextCall a) fuel t := by
  classical
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let ρ := Measure.pi (fun _ : {q : Address R g os B // q≠a}=>clockMeasure)
  let E : Set (Address R g os B→ℝ) := {get | ((callScan (nextCall a) fuel t).run get).2=true}
  have hE : MeasurableSet E := by
    exact (scanner_measurable (fun x : Address R g os B→ℝ => x) measurable_pi_apply
      _ fuel (fun _=>t) measurable_const _).event (fun p=>p.2=true)
  have hPre : withClock a ⁻¹' E=(univ : Set ℝ)×ˢ{rest | childPass a fuel t rest} := by
    ext z
    simp only [mem_preimage,E,mem_setOf_eq,mem_prod,mem_univ,true_and,childPass]
    rw [child_ignores_parent_clock a fuel hCap t z.1 0 z.2]
  change ρ _ = (Measure.pi (fun _ : Address R g os B=>clockMeasure)) E
  rw [←(withClock_preserves clockMeasure a).measure_preimage hE.nullMeasurableSet,
    hPre,Measure.prod_prod,measure_univ,one_mul]

theorem occurrence_failure_exact_callMass_integral
    (a : Address R g os B) (fuel : ℕ) (hCap : a.1.history.back.length+fuel≤B) (s : ℝ) :
    failMass a fuel s=1-∫⁻ t in Iio s,callMass (nextCall a) fuel t ∂clockMeasure := by
  classical
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  unfold failMass
  rw [raw_failure_complement clockMeasure a fuel hCap s]
  simp only [candidate_proper_child_section_eq_callMass a fuel hCap]

theorem retained_removed_factor_lower
    (a : Address R g os B) (fuel : ℕ) (hCap : a.1.history.back.length+fuel≤B)
    (s D β : ℝ) (hD : 0<D) (hs : s∈Icc (0:ℝ) 1) (hβ : 0≤β)
    (hUpper : ∀ t∈Icc (0:ℝ) 1,
      callMass (nextCall a) fuel t≤ENNReal.ofReal β*weightENN D t) :
    1-ENNReal.ofReal (β*paidWindowMass D s)≤failMass a fuel s := by
  classical
  rw [occurrence_failure_exact_callMass_integral a fuel hCap s]
  apply tsub_le_tsub le_rfl
  calc
    _ ≤ ∫⁻ t in Iio s,ENNReal.ofReal β*weightENN D t ∂clockMeasure := by
      apply lintegral_mono_ae
      rw [clock_paid_window_measure_eq s hs]
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=s))] with t ht
      exact hUpper t ⟨ht.1.le,ht.2.trans hs.2⟩
    _ = _ := by
      rw [lintegral_const_mul _ (weightENN_measurable D),weight_clock_paid_window hD hs,
        ENNReal.ofReal_mul hβ]

end
end JSP960.TrueFourCycle


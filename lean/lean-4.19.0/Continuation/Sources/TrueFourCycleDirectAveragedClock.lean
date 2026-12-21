module

public import TrueFourCycleDirectNuisancePrice
public import TrueFourCycleDirectGateMixedBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.WitnessMass JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.CodegreeMomentAssembly MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance : Countable Offer :=
  Function.Injective.countable (f := fun a : Offer => (a.a, a.b, a.c))
    (by intro a b h; cases a; cases b; simp_all)

theorem direct_off_triple_profile_measurable (n : ℕ) (seen : Finset ℕ)
    (E : Fin 3→Edge) (h : PrefixTrace (lowerCommonSteps n)) :
    Measurable fun s : ℝ=>nativeDirectOffMixedMass n seen E s true h := by
  classical
  let g := host (physicalCompleteGraph n) h
  let os := nativeDirectOffRoster n seen h
  let X := OfferType os→ℝ
  let μ : Measure X := PriorityClockLaw.clockMeasure clockMeasure
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  let K : Set (ℝ×X) := {x | ∀ j : Fin 3,E j∈(scan g
    (openedOrder os (forwardNamedPrio x.2) (if j=0 then 1 else x.1))).1}
  have hGet T : Measurable fun x : ℝ×X=>forwardNamedPrio x.2 T := by
    by_cases hT : T∈os.toFinset
    · simpa [forwardNamedPrio,hT,X] using
        (measurable_pi_apply (⟨T,hT⟩:OfferType os)).comp measurable_snd
    · simp [forwardNamedPrio,hT]
  have hK : MeasurableSet K := by
    unfold K
    rw [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro j
    let cutoff (x : ℝ × X) := if j = 0 then 1 else x.1
    have hCutoff : Measurable cutoff := by
      by_cases hj : j = 0
      · simp [cutoff, hj]
      · simpa [cutoff, hj] using (measurable_fst : Measurable (Prod.fst : ℝ × X → ℝ))
    exact (opened_order_variable_measurable_fibers os _ hGet cutoff hCutoff).event
      (fun L => E j ∈ (scan g L).1)
  simpa [K,μ,X,g,os,nativeDirectOffMixedMass,Function.comp_def] using
    (measurable_measure_prodMk_left (ν:=μ) hK).ennreal_toReal

theorem direct_off_triple_profile_integrable (n : ℕ) (seen : Finset ℕ)
    (E : Fin 3→Edge) (h : PrefixTrace (lowerCommonSteps n)) :
    Integrable (fun s : ℝ=>nativeDirectOffMixedMass n seen E s true h) clockMeasure := by
  apply (integrable_const (1:ℝ)).mono'
    (direct_off_triple_profile_measurable n seen E h).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro s
  unfold nativeDirectOffMixedMass
  simp only [Bool.true_eq,if_true,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
  let μ := PriorityClockLaw.clockMeasure (I:=OfferType (nativeDirectOffRoster n seen h)) clockMeasure
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  exact (ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ _))).trans_eq
    (by simp [μ])

/-- Outer finite sum and the physical independent candidate clock commute.
The clean term is integrated at its actual weight, rather than its sup. -/
theorem direct_annealed_time_budget {X : Type*} (Q : OutcomeLaw X)
    (A : X→ℝ→ℝ) (q₀ B D : ℝ) (hD : 0<D)
    (hI : ∀ h∈Q.outcomes,Integrable (A h) clockMeasure)
    (hP : ∀ s∈Ioc (0:ℝ) 1,∑ h∈Q.outcomes,Q.weight h*A h s≤q₀*weight D s+B) :
    (∑ h∈Q.outcomes,Q.weight h*(∫ s,A h s ∂clockMeasure))≤q₀*timeBudget D+B := by
  classical
  have hInt : ∀ h∈Q.outcomes,Integrable (fun s=>Q.weight h*A h s) clockMeasure :=
    fun h hh=>(hI h hh).const_mul _
  calc
    _ = ∫ s,∑ h∈Q.outcomes,Q.weight h*A h s ∂clockMeasure := by
      rw [integral_finset_sum Q.outcomes hInt]
      simp_rw [integral_const_mul]
    _ ≤ q₀*timeBudget D+B := by
      have hM : IntegrableOn (fun s=>∑ h∈Q.outcomes,Q.weight h*A h s) (Ioc (0:ℝ) 1) :=
        integrable_finset_sum Q.outcomes hInt
      have hE : IntegrableOn (fun _s : ℝ=>B) (Ioc (0:ℝ) 1) := by
        change Integrable _ clockMeasure
        exact integrable_const _
      have hp (s : ℝ) (hs : s∈Ioc (0:ℝ) 1) :
          (∑ h∈Q.outcomes,Q.weight h*A h s)≤q₀*(1:ℝ)*weight D s+B := by simpa using hP s hs
      have h := direct_gate_mixed_budget (C:=q₀) (β:=1) hD _ (fun _=>B) hM hE hp
      change (∫ s,∑ h∈Q.outcomes,Q.weight h*A h s ∂clockMeasure)≤
        q₀*1*timeBudget D+(∫ _s : ℝ,B ∂clockMeasure) at h
      simpa using h

end
end JSP960.TrueFourCycle

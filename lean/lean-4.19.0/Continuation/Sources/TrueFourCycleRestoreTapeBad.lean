module

public import TrueFourCycleRestorePacketCoverage
public import TrueFourCycleRestoreCleanScoreCompare
public import TrueFourCycleHigherOffActualGateMeasurable
public import TrueFourCycleActualTimedMeasurability
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open scoped Classical
noncomputable section

theorem restore_actual_first_excess_measurable
    {n : ℕ} (a b c d : Fin n) (all : Finset Offer) (g : Graph) (F : Finset Edge)
    {J : ℕ} {D η : ℝ} (R : RestoreRimPrefixPacket a b c d all g F J D η) :
    let os := restoreExternalSuffix a b c d all g
    let k := nativeTerminalDepth n
    let P := actualPresentation (Fin J) g os k (restore_external_suffix_eligible a b c d all g)
    MeasurableSet {x : OfferType os×Fin 1→ℝ |
      1≤(extraSnapshot P (restoreRimSeed g a b c d) (restoreRimVertices a b c d)
        (mixedTrace P k (restoreRimJobs R.edges k x))).card} := by
  intro os k P
  let X := OfferType os × Fin 1→ℝ
  let Js : List (X→MixedJob (Address (Fin J) g os k) (Call (Fin J) g os k) ℝ) :=
    List.ofFn (fun i : Fin J=>fun x=>⟨fun o=>rawReplicaPriority os x (fun _=>0) o.2.val,
      restoreRoot R.edges k i,1⟩)
  have hGet (job : X→MixedJob (Address (Fin J) g os k) (Call (Fin J) g os k) ℝ) (hJ : job∈Js)
      (o : Address (Fin J) g os k) : Measurable (fun x=>(job x).get o) := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hJ
    exact higher_off_raw_replica_priority_measurable os (fun _=>0) o.2.val
  have hRoot (job : X→MixedJob (Address (Fin J) g os k) (Call (Fin J) g os k) ℝ) (hJ : job∈Js) :
      ∃ r,∀ x,(job x).root=r := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hJ
    exact ⟨restoreRoot R.edges k i,fun _=>rfl⟩
  have hCut (job : X→MixedJob (Address (Fin J) g os k) (Call (Fin J) g os k) ℝ) (hJ : job∈Js) :
      Measurable (fun x=>(job x).cutoff) := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hJ
    exact measurable_const
  have h := actual_mixed_trace_measurable P k Js hGet hRoot hCut
  simpa only [Js,restoreRimJobs,List.map_ofFn,Function.comp_def] using
    h.event (fun w=>1≤(extraSnapshot P (restoreRimSeed g a b c d)
      (restoreRimVertices a b c d) w).card)

/-- Use the strict higher-OFF one-bank raw gate (same indexed
    catalogue and merely W=1). With that gate true, the complement
    of the paid positive-excess event is literally zero excess. -/
theorem restore_one_bank_zero_or_paid {n : ℕ} (a b c d : Fin n)
    (all : Finset Offer) (g : Graph) (F : Finset Edge) {J : ℕ} {D η : ℝ}
    (R : RestoreRimPrefixPacket a b c d all g F J D η) :
    let os := restoreExternalSuffix a b c d all g
    let k := nativeTerminalDepth n
    let P := actualPresentation (Fin J) g os k (restore_external_suffix_eligible a b c d all g)
    ∀ x : OfferType os×Fin 1→ℝ,
      higherOffTerminalClockGate k x →
      extraSnapshot P (restoreRimSeed g a b c d) (restoreRimVertices a b c d)
        (mixedTrace P k (restoreRimJobs R.edges k x))=∅ ∨
       restorePaidExcess a b c d all g F J D η R x := by
  intro os k P x hGate
  let s := extraSnapshot P (restoreRimSeed g a b c d) (restoreRimVertices a b c d)
    (mixedTrace P k (restoreRimJobs R.edges k x))
  by_cases hS : s=∅
  · exact Or.inl hS
  · have hp : 1≤s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    exact Or.inr ⟨hGate.1,hGate.2.2 (fun _=>0),hp⟩

/-- On a clock chart preserving the original one-bank marginal, the
    clean-vs-private read error uses exactly those two actual events. -/
theorem restore_coupled_one_bank_error {I X : Type*} [MeasurableSpace I] [MeasurableSpace X]
    (μ : Measure I) [IsProbabilityMeasure μ] (ν : Measure X) [IsProbabilityMeasure ν]
    (φ : X→I) (hP : MeasurePreserving φ ν μ) (A B : Set I)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (raw ref : X→ℝ) (hRaw : Integrable raw ν) (hRef : Integrable ref ν)
    (q : ℝ) (hq : 0≤q) (m : ℕ)
    (hR : ∀ᵐ x ∂ν,|raw x|≤2*q^m ∧ |ref x|≤2*q^m)
    (hClean : ∀ᵐ x ∂ν,φ x∉A → φ x∉B → raw x=ref x) :
    |(∫ x,raw x ∂ν)-(∫ x,ref x ∂ν)|≤4*q^m*((μ A).toReal+(μ B).toReal) := by
  have hU := restore_integral_error_supported_on_bad ν (φ⁻¹'(A∪B))
    ((hA.union hB).preimage hP.measurable) raw ref hRaw hRef (4*q^m)
    (hR.mono (fun x hx=>(abs_sub _ _).trans
      ((add_le_add hx.1 hx.2).trans_eq (by ring))))
    (hClean.mono (fun x hx h=>hx (fun hA=>h (Or.inl hA)) (fun hB=>h (Or.inr hB))))
  rw [hP.measure_preimage (hA.union hB).nullMeasurableSet] at hU
  refine hU.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [←ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩)
    (measure_union_le A B)

end
end JSP960.TrueFourCycle
